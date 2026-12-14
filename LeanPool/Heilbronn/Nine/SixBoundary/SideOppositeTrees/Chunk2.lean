/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block16

public import LeanPool.Heilbronn.Nine.SixBoundary.SideOppositeModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Side/opposite certificates, chunk 2 (2326 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySideOpposite.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Word 23, branch `x_low`. -/
noncomputable def residualTree1 : Cover.Tree Split :=
  .cert (certificate2988)

theorem res23_0_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 23 ++ [Sum.inr (res23.getD 0
    0)]) residualTree1 = true := by
  tree_decide

/-- Word 23, branch `y_low`. -/
noncomputable def residualTree2 : Cover.Tree Split :=
  .cert (certificate2989)

theorem res23_1_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 23 ++ [Sum.inr (res23.getD 1
    0)]) residualTree2 = true := by
  tree_decide

/-- Word 23, branch `l_low`. -/
noncomputable def residualTree3 : Cover.Tree Split :=
  .cert (certificate2986)

theorem res23_2_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 23 ++ [Sum.inr (res23.getD 2
    0)]) residualTree3 = true := by
  tree_decide

/-- Word 23, branch `l_high`. -/
noncomputable def residualTree4 : Cover.Tree Split :=
  .cert (certificate2985)

theorem res23_3_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 23 ++ [Sum.inr (res23.getD 3
    0)]) residualTree4 = true := by
  tree_decide

/-- Word 23, branch `m_low`. -/
noncomputable def residualTree5 : Cover.Tree Split :=
  .cert (certificate2987)

theorem res23_4_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 23 ++ [Sum.inr (res23.getD 4
    0)]) residualTree5 = true := by
  tree_decide

/-- Word 23, branch `g_high`. -/
noncomputable def residualTree6 : Cover.Tree Split :=
  .cert (certificate2984)

theorem res23_5_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 23 ++ [Sum.inr (res23.getD 5
    0)]) residualTree6 = true := by
  tree_decide

/-- Word 23, branch `c_low`. -/
noncomputable def residualTree7 : Cover.Tree Split :=
  .cert (certificate2983)

theorem res23_6_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 23 ++ [Sum.inr (res23.getD 6
    0)]) residualTree7 = true := by
  tree_decide

/-- Word 24 `[3, 2, 4, 3, 5, 4, 3, 4]`. -/
noncomputable def tree24 : Cover.Tree Split :=
  .cert (certificate2990)

theorem tree24_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 24) tree24 = true := by
  tree_decide

/-- Word 25 `[3, 2, 4, 4, 5, 4, 3, 3]`. -/
noncomputable def tree25 : Cover.Tree Split :=
  .cert (certificate2991)

theorem tree25_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 25) tree25 = true := by
  tree_decide

/-- Word 26 `[3, 2, 5, 4, 5, 4, 3, 2]`. -/
noncomputable def tree26 : Cover.Tree Split :=
  .cert (certificate2992)

theorem tree26_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 26) tree26 = true := by
  tree_decide

/-- Word 27 `[3, 3, 2, 1, 4, 6, 5, 4]`. -/
noncomputable def tree27 : Cover.Tree Split :=
  .cert (certificate2993)

theorem tree27_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 27) tree27 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundarySideOpposite.Model
