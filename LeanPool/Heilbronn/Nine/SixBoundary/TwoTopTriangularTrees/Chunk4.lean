/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block29
public import LeanPool.Heilbronn.Nine.CertificateData.Block30
public import LeanPool.Heilbronn.Nine.CertificateData.Block31

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoTopTriangularModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Triangular two-top certificates, chunk 4 (2452 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Cell 88: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [4, 3, 2, 2, 2, 4, 4]`. -/
noncomputable def coverCell89 : Cover.Tree Split :=
  .cert (certificate4950)

theorem cell_1_36_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 36) coverCell89 = true := by
  tree_decide

/-- Cell 89: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [4, 3, 2, 3, 2, 4, 3]`. -/
noncomputable def coverCell90 : Cover.Tree Split :=
  .cert (certificate4951)

theorem cell_1_37_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 37) coverCell90 = true := by
  tree_decide

/-- Cell 90: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [4, 3, 3, 2, 1, 3, 5]`. -/
noncomputable def coverCell91 : Cover.Tree Split :=
  .cert (certificate4953)

theorem cell_1_38_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 38) coverCell91 = true := by
  tree_decide

/-- Cell 91: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [4, 3, 3, 2, 2, 3, 4]`. -/
noncomputable def coverCell92 : Cover.Tree Split :=
  .cert (certificate4954)

theorem cell_1_39_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 39) coverCell92 = true := by
  tree_decide

/-- Cell 92: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [4, 3, 3, 3, 2, 3, 3]`. -/
noncomputable def coverCell93 : Cover.Tree Split :=
  .cert (certificate4955)

theorem cell_1_40_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 40) coverCell93 = true := by
  tree_decide

/-- Cell 93: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [4, 3, 4, 3, 2, 3, 2]`. -/
noncomputable def coverCell94 : Cover.Tree Split :=
  .cert (certificate4956)

theorem cell_1_41_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 41) coverCell94 = true := by
  tree_decide

/-- Cell 94: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [4, 4, 3, 2, 1, 2, 5]`. -/
noncomputable def coverCell95 : Cover.Tree Split :=
  .cert (certificate4957)

theorem cell_1_42_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 42) coverCell95 = true := by
  tree_decide

/-- Cell 95: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [4, 4, 3, 2, 2, 2, 4]`. -/
noncomputable def coverCell96 : Cover.Tree Split :=
  .cert (certificate4958)

theorem cell_1_43_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 43) coverCell96 = true := by
  tree_decide

/-- Cell 96: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [4, 4, 3, 3, 2, 2, 3]`. -/
noncomputable def coverCell97 : Cover.Tree Split :=
  .cert (certificate4959)

theorem cell_1_44_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 44) coverCell97 = true := by
  tree_decide

/-- Cell 97: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [4, 4, 4, 3, 2, 2, 2]`. -/
noncomputable def coverCell98 : Cover.Tree Split :=
  .cert (certificate4960)

theorem cell_1_45_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 45) coverCell98 = true := by
  tree_decide

/-- Cell 98: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [4, 5, 4, 3, 2, 2, 1]`. -/
noncomputable def coverCell99 : Cover.Tree Split :=
  .cert (certificate4961)

theorem cell_1_46_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 46) coverCell99 = true := by
  tree_decide

/-- Cell 99: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [5, 4, 3, 2, 1, 1, 5]`. -/
noncomputable def coverCell100 : Cover.Tree Split :=
  .cert (certificate4962)

theorem cell_1_47_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 47) coverCell100 = true := by
  tree_decide

/-- Cell 100: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [5, 4, 3, 2, 2, 1, 4]`. -/
noncomputable def coverCell101 : Cover.Tree Split :=
  .cert (certificate4704)

theorem cell_1_48_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 48) coverCell101 = true := by
  tree_decide

/-- Cell 101: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [5, 4, 3, 3, 2, 1, 3]`. -/
noncomputable def coverCell102 : Cover.Tree Split :=
  .cert (certificate4705)

theorem cell_1_49_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 49) coverCell102 = true := by
  tree_decide

/-- Cell 102: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [5, 4, 4, 3, 2, 1, 2]`. -/
noncomputable def coverCell103 : Cover.Tree Split :=
  .cert (certificate4706)

theorem cell_1_50_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 50) coverCell103 = true := by
  tree_decide

/-- Cell 103: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [5, 5, 4, 3, 2, 1, 1]`. -/
noncomputable def coverCell104 : Cover.Tree Split :=
  .cert (certificate4707)

theorem cell_1_51_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 51) coverCell104 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model
