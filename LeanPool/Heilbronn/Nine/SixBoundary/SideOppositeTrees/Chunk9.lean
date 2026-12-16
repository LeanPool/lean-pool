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

/-! # Side/opposite certificates, chunk 9 (809 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySideOpposite.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Word 93 `[6, 5, 4, 3, 2, 2, 1, 5]`. -/
noncomputable def tree93 : Cover.Tree Split :=
  .cert (certificate3071)

theorem tree93_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 93) tree93 = true := by
  tree_decide

/-- Word 94 `[6, 5, 4, 3, 3, 2, 1, 4]`. -/
noncomputable def tree94 : Cover.Tree Split :=
  .cert (certificate3072)

theorem tree94_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 94) tree94 = true := by
  tree_decide

/-- Word 95 `[6, 5, 4, 4, 3, 2, 1, 3]`. -/
noncomputable def tree95 : Cover.Tree Split :=
  .cert (certificate3073)

theorem tree95_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 95) tree95 = true := by
  tree_decide

/-- Word 96 `[6, 5, 5, 4, 3, 2, 1, 2]`. -/
noncomputable def tree96 : Cover.Tree Split :=
  .cert (certificate3074)

theorem tree96_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 96) tree96 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundarySideOpposite.Model
