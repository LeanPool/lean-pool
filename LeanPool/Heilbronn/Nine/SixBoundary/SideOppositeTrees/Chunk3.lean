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

/-! # Side/opposite certificates, chunk 3 (2392 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySideOpposite.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Word 28 `[3, 3, 2, 2, 4, 5, 5, 4]`. -/
noncomputable def tree28 : Cover.Tree Split :=
  .cert (certificate2994)

theorem tree28_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 28) tree28 = true := by
  tree_decide

/-- Word 29 `[3, 3, 2, 3, 4, 5, 4, 4]`. -/
noncomputable def tree29 : Cover.Tree Split :=
  .cert (certificate2995)

theorem tree29_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 29) tree29 = true := by
  tree_decide

/-- Word 30 `[3, 3, 2, 4, 4, 5, 4, 3]`. -/
noncomputable def tree30 : Cover.Tree Split :=
  .cert (certificate2997)

theorem tree30_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 30) tree30 = true := by
  tree_decide

/-- Word 31 `[3, 3, 3, 2, 4, 4, 5, 4]`. -/
noncomputable def tree31 : Cover.Tree Split :=
  .cert (certificate2998)

theorem tree31_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 31) tree31 = true := by
  tree_decide

/-- Word 32 `[3, 3, 3, 3, 4, 4, 4, 4]`. -/
noncomputable def tree32 : Cover.Tree Split :=
  .cert (certificate2999)

theorem tree32_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 32) tree32 = true := by
  tree_decide

/-- Word 33 `[3, 3, 3, 4, 4, 4, 4, 3]`. -/
noncomputable def tree33 : Cover.Tree Split :=
  .cert (certificate3000)

theorem tree33_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 33) tree33 = true := by
  tree_decide

/-- Word 34 `[3, 3, 4, 3, 4, 4, 3, 4]`. -/
noncomputable def tree34 : Cover.Tree Split :=
  .cert (certificate3001)

theorem tree34_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 34) tree34 = true := by
  tree_decide

/-- Word 35 `[3, 3, 4, 4, 4, 4, 3, 3]`. -/
noncomputable def tree35 : Cover.Tree Split :=
  .cert (certificate3002)

theorem tree35_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 35) tree35 = true := by
  tree_decide

/-- Word 36 `[3, 3, 5, 4, 4, 4, 3, 2]`. -/
noncomputable def tree36 : Cover.Tree Split :=
  .cert (certificate3003)

theorem tree36_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 36) tree36 = true := by
  tree_decide

/-- Word 37 `[3, 4, 3, 2, 4, 3, 5, 4]`. -/
noncomputable def tree37 : Cover.Tree Split :=
  .cert (certificate3004)

theorem tree37_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 37) tree37 = true := by
  tree_decide

/-- Word 38 `[3, 4, 3, 3, 4, 3, 4, 4]`. -/
noncomputable def tree38 : Cover.Tree Split :=
  .cert (certificate3005)

theorem tree38_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 38) tree38 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundarySideOpposite.Model
