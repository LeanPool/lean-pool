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

/-! # Side/opposite certificates, chunk 5 (2457 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySideOpposite.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Word 51 `[4, 3, 2, 3, 3, 5, 4, 4]`. -/
noncomputable def tree51 : Cover.Tree Split :=
  .cert (certificate3020)

theorem tree51_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 51) tree51 = true := by
  tree_decide

/-- Word 52 `[4, 3, 2, 4, 3, 5, 4, 3]`. -/
noncomputable def tree52 : Cover.Tree Split :=
  .cert (certificate3021)

theorem tree52_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 52) tree52 = true := by
  tree_decide

/-- Word 53 `[4, 3, 3, 2, 2, 4, 5, 5]`. -/
noncomputable def tree53 : Cover.Tree Split :=
  .cert (certificate3022)

theorem tree53_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 53) tree53 = true := by
  tree_decide

/-- Word 54, branch `x_low`. -/
noncomputable def residualTree14 : Cover.Tree Split :=
  .cert (certificate3023)

theorem res54_0_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 54 ++ [Sum.inr (res54.getD 0
    0)]) residualTree14 = true := by
  tree_decide

/-- Word 54, branch `y_low`. -/
noncomputable def residualTree15 : Cover.Tree Split :=
  .cert (certificate3024)

theorem res54_1_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 54 ++ [Sum.inr (res54.getD 1
    0)]) residualTree15 = true := by
  tree_decide

/-- Word 55 `[4, 3, 3, 3, 2, 4, 4, 5]`. -/
noncomputable def tree55 : Cover.Tree Split :=
  .cert (certificate3025)

theorem tree55_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 55) tree55 = true := by
  tree_decide

/-- Word 56 `[4, 3, 3, 3, 3, 4, 4, 4]`. -/
noncomputable def tree56 : Cover.Tree Split :=
  .cert (certificate3026)

theorem tree56_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 56) tree56 = true := by
  tree_decide

/-- Word 57 `[4, 3, 3, 4, 3, 4, 4, 3]`. -/
noncomputable def tree57 : Cover.Tree Split :=
  .cert (certificate3027)

theorem tree57_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 57) tree57 = true := by
  tree_decide

/-- Word 58 `[4, 3, 4, 3, 2, 4, 3, 5]`. -/
noncomputable def tree58 : Cover.Tree Split :=
  .cert (certificate3028)

theorem tree58_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 58) tree58 = true := by
  tree_decide

/-- Word 59 `[4, 3, 4, 3, 3, 4, 3, 4]`. -/
noncomputable def tree59 : Cover.Tree Split :=
  .cert (certificate3029)

theorem tree59_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 59) tree59 = true := by
  tree_decide

/-- Word 60 `[4, 3, 4, 4, 3, 4, 3, 3]`. -/
noncomputable def tree60 : Cover.Tree Split :=
  .cert (certificate3031)

theorem tree60_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 60) tree60 = true := by
  tree_decide

/-- Word 61 `[4, 3, 5, 4, 3, 4, 3, 2]`. -/
noncomputable def tree61 : Cover.Tree Split :=
  .cert (certificate3032)

theorem tree61_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 61) tree61 = true := by
  tree_decide

/-- Word 62 `[4, 4, 3, 2, 2, 3, 5, 5]`. -/
noncomputable def tree62 : Cover.Tree Split :=
  .cert (certificate3033)

theorem tree62_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 62) tree62 = true := by
  tree_decide

/-- Word 63 `[4, 4, 3, 2, 3, 3, 5, 4]`. -/
noncomputable def tree63 : Cover.Tree Split :=
  .cert (certificate3034)

theorem tree63_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 63) tree63 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundarySideOpposite.Model
