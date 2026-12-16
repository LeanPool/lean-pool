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

/-! # Side/opposite certificates, chunk 4 (2337 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySideOpposite.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Word 39 `[3, 4, 3, 4, 4, 3, 4, 3]`. -/
noncomputable def tree39 : Cover.Tree Split :=
  .cert (certificate3006)

theorem tree39_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 39) tree39 = true := by
  tree_decide

/-- Word 40 `[3, 4, 4, 3, 4, 3, 3, 4]`. -/
noncomputable def tree40 : Cover.Tree Split :=
  .cert (certificate3008)

theorem tree40_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 40) tree40 = true := by
  tree_decide

/-- Word 41 `[3, 4, 4, 4, 4, 3, 3, 3]`. -/
noncomputable def tree41 : Cover.Tree Split :=
  .cert (certificate3009)

theorem tree41_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 41) tree41 = true := by
  tree_decide

/-- Word 42 `[3, 4, 5, 4, 4, 3, 3, 2]`. -/
noncomputable def tree42 : Cover.Tree Split :=
  .cert (certificate3010)

theorem tree42_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 42) tree42 = true := by
  tree_decide

/-- Word 43 `[3, 5, 4, 3, 4, 3, 2, 4]`. -/
noncomputable def tree43 : Cover.Tree Split :=
  .cert (certificate3011)

theorem tree43_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 43) tree43 = true := by
  tree_decide

/-- Word 44 `[3, 5, 4, 4, 4, 3, 2, 3]`. -/
noncomputable def tree44 : Cover.Tree Split :=
  .cert (certificate3012)

theorem tree44_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 44) tree44 = true := by
  tree_decide

/-- Word 45 `[3, 5, 5, 4, 4, 3, 2, 2]`. -/
noncomputable def tree45 : Cover.Tree Split :=
  .cert (certificate3013)

theorem tree45_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 45) tree45 = true := by
  tree_decide

/-- Word 46 `[4, 3, 2, 1, 2, 6, 5, 5]`. -/
noncomputable def tree46 : Cover.Tree Split :=
  .cert (certificate3014)

theorem tree46_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 46) tree46 = true := by
  tree_decide

/-- Word 47 `[4, 3, 2, 1, 3, 6, 5, 4]`. -/
noncomputable def tree47 : Cover.Tree Split :=
  .cert (certificate3015)

theorem tree47_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 47) tree47 = true := by
  tree_decide

/-- Word 48 `[4, 3, 2, 2, 2, 5, 5, 5]`. -/
noncomputable def tree48 : Cover.Tree Split :=
  .cert (certificate3016)

theorem tree48_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 48) tree48 = true := by
  tree_decide

/-- Word 49 `[4, 3, 2, 2, 3, 5, 5, 4]`. -/
noncomputable def tree49 : Cover.Tree Split :=
  .cert (certificate3017)

theorem tree49_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 49) tree49 = true := by
  tree_decide

/-- Word 50 `[4, 3, 2, 3, 2, 5, 4, 5]`. -/
noncomputable def tree50 : Cover.Tree Split :=
  .cert (certificate3019)

theorem tree50_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 50) tree50 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundarySideOpposite.Model
