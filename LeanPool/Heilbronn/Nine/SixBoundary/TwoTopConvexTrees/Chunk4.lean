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

/-! # Convex two-top certificates, chunk 4 (2420 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopConvex.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Word 50 `[3, 6, 5, 4, 4, 3, 2, 1]`. -/
noncomputable def tree50 : Cover.Tree Split :=
  .cert (certificate4652)

theorem tree50_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 50) tree50 = true := by
  tree_decide

/-- Word 51 `[4, 3, 2, 3, 2, 5, 4, 5]`. -/
noncomputable def tree51 : Cover.Tree Split :=
  .cert (certificate4653)

theorem tree51_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 51) tree51 = true := by
  tree_decide

/-- Word 52 `[4, 3, 2, 3, 3, 5, 4, 4]`. -/
noncomputable def tree52 : Cover.Tree Split :=
  .cert (certificate4654)

theorem tree52_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 52) tree52 = true := by
  tree_decide

/-- Word 53 `[4, 3, 2, 4, 3, 5, 4, 3]`. -/
noncomputable def tree53 : Cover.Tree Split :=
  .cert (certificate4655)

theorem tree53_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 53) tree53 = true := by
  tree_decide

/-- Word 54 `[4, 3, 3, 3, 2, 4, 4, 5]`. -/
noncomputable def tree54 : Cover.Tree Split :=
  .cert (certificate4656)

theorem tree54_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 54) tree54 = true := by
  tree_decide

/-- Word 55 `[4, 3, 3, 3, 3, 4, 4, 4]`. -/
noncomputable def tree55 : Cover.Tree Split :=
  .cert (certificate4657)

theorem tree55_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 55) tree55 = true := by
  tree_decide

/-- Word 56 `[4, 3, 3, 4, 3, 4, 4, 3]`. -/
noncomputable def tree56 : Cover.Tree Split :=
  .cert (certificate4658)

theorem tree56_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 56) tree56 = true := by
  tree_decide

/-- Word 57 `[4, 3, 4, 3, 2, 4, 3, 5]`. -/
noncomputable def tree57 : Cover.Tree Split :=
  .cert (certificate4659)

theorem tree57_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 57) tree57 = true := by
  tree_decide

/-- Word 58 `[4, 3, 4, 3, 3, 4, 3, 4]`. -/
noncomputable def tree58 : Cover.Tree Split :=
  .cert (certificate4660)

theorem tree58_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 58) tree58 = true := by
  tree_decide

/-- Word 59 `[4, 3, 4, 4, 3, 4, 3, 3]`. -/
noncomputable def tree59 : Cover.Tree Split :=
  .cert (certificate4661)

theorem tree59_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 59) tree59 = true := by
  tree_decide

/-- Word 60 `[4, 3, 5, 4, 3, 4, 3, 2]`. -/
noncomputable def tree60 : Cover.Tree Split :=
  .cert (certificate4663)

theorem tree60_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 60) tree60 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopConvex.Model
