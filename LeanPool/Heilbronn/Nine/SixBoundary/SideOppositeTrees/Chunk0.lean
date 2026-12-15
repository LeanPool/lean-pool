/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block16
public import LeanPool.Heilbronn.Nine.CertificateData.Block17

public import LeanPool.Heilbronn.Nine.SixBoundary.SideOppositeModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Side/opposite certificates, chunk 0 (2330 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySideOpposite.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Word 0 `[1, 2, 6, 5, 5, 4, 3, 2]`. -/
noncomputable def tree0 : Cover.Tree Split :=
  .cert (certificate2967)

theorem tree0_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 0) tree0 = true := by
  tree_decide

/-- Word 1 `[1, 3, 6, 5, 4, 4, 3, 2]`. -/
noncomputable def tree1 : Cover.Tree Split :=
  .cert (certificate2968)

theorem tree1_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 1) tree1 = true := by
  tree_decide

/-- Word 2 `[1, 4, 6, 5, 4, 3, 3, 2]`. -/
noncomputable def tree2 : Cover.Tree Split :=
  .cert (certificate2979)

theorem tree2_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 2) tree2 = true := by
  tree_decide

/-- Word 3 `[1, 5, 6, 5, 4, 3, 2, 2]`. -/
noncomputable def tree3 : Cover.Tree Split :=
  .cert (certificate2996)

theorem tree3_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 3) tree3 = true := by
  tree_decide

/-- Word 4 `[2, 2, 2, 5, 5, 5, 4, 3]`. -/
noncomputable def tree4 : Cover.Tree Split :=
  .cert (certificate3007)

theorem tree4_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 4) tree4 = true := by
  tree_decide

/-- Word 5 `[2, 2, 3, 5, 5, 4, 4, 3]`. -/
noncomputable def tree5 : Cover.Tree Split :=
  .cert (certificate3018)

theorem tree5_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 5) tree5 = true := by
  tree_decide

/-- Word 6 `[2, 2, 4, 5, 5, 4, 3, 3]`. -/
noncomputable def tree6 : Cover.Tree Split :=
  .cert (certificate3030)

theorem tree6_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 6) tree6 = true := by
  tree_decide

/-- Word 7 `[2, 2, 5, 5, 5, 4, 3, 2]`. -/
noncomputable def tree7 : Cover.Tree Split :=
  .cert (certificate3043)

theorem tree7_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 7) tree7 = true := by
  tree_decide

/-- Word 8 `[2, 3, 2, 5, 4, 5, 4, 3]`. -/
noncomputable def tree8 : Cover.Tree Split :=
  .cert (certificate3054)

theorem tree8_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 8) tree8 = true := by
  tree_decide

/-- Word 9 `[2, 3, 3, 5, 4, 4, 4, 3]`. -/
noncomputable def tree9 : Cover.Tree Split :=
  .cert (certificate3067)

theorem tree9_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 9) tree9 = true := by
  tree_decide

/-- Word 10 `[2, 3, 4, 5, 4, 4, 3, 3]`. -/
noncomputable def tree10 : Cover.Tree Split :=
  .cert (certificate2969)

theorem tree10_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 10) tree10 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundarySideOpposite.Model
