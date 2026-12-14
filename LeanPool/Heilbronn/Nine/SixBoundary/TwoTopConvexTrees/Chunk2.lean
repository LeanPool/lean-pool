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

/-! # Convex two-top certificates, chunk 2 (2453 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopConvex.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Word 31, branch `l_high`. -/
noncomputable def residualTree9 : Cover.Tree Split :=
  .cert (certificate4629)

theorem res31_1_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 31 ++ [Sum.inr (res31.getD 1
    0)]) residualTree9 = true := by
  tree_decide

/-- Word 31, branch `m_low`. -/
noncomputable def residualTree10 : Cover.Tree Split :=
  .cert (certificate4631)

theorem res31_2_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 31 ++ [Sum.inr (res31.getD 2
    0)]) residualTree10 = true := by
  tree_decide

/-- Word 31, branch `g_high`. -/
noncomputable def residualTree11 : Cover.Tree Split :=
  .cert (certificate4627)

theorem res31_3_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 31 ++ [Sum.inr (res31.getD 3
    0)]) residualTree11 = true := by
  tree_decide

/-- Word 31, branch `c_low`. -/
noncomputable def residualTree12 : Cover.Tree Split :=
  .cert (certificate4626)

theorem res31_4_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 31 ++ [Sum.inr (res31.getD 4
    0)]) residualTree12 = true := by
  tree_decide

/-- Word 31, branch `k_low`. -/
noncomputable def residualTree13 : Cover.Tree Split :=
  .cert (certificate4628)

theorem res31_5_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 31 ++ [Sum.inr (res31.getD 5
    0)]) residualTree13 = true := by
  tree_decide

/-- Word 32 `[3, 2, 4, 3, 5, 4, 3, 4]`. -/
noncomputable def tree32 : Cover.Tree Split :=
  .cert (certificate4632)

theorem tree32_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 32) tree32 = true := by
  tree_decide

/-- Word 33 `[3, 2, 4, 4, 5, 4, 3, 3]`. -/
noncomputable def tree33 : Cover.Tree Split :=
  .cert (certificate4633)

theorem tree33_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 33) tree33 = true := by
  tree_decide

/-- Word 34 `[3, 2, 5, 4, 5, 4, 3, 2]`. -/
noncomputable def tree34 : Cover.Tree Split :=
  .cert (certificate4634)

theorem tree34_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 34) tree34 = true := by
  tree_decide

/-- Word 35 `[3, 3, 2, 3, 4, 5, 4, 4]`. -/
noncomputable def tree35 : Cover.Tree Split :=
  .cert (certificate4635)

theorem tree35_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 35) tree35 = true := by
  tree_decide

/-- Word 36 `[3, 3, 2, 4, 4, 5, 4, 3]`. -/
noncomputable def tree36 : Cover.Tree Split :=
  .cert (certificate4636)

theorem tree36_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 36) tree36 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopConvex.Model
