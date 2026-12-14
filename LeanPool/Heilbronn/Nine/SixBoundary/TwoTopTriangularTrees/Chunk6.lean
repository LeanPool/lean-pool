/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block29

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoTopTriangularModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Triangular two-top certificates, chunk 6 (2292 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Cell 124: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 2, 1, 3, 5, 4, 3]`. -/
noncomputable def coverCell125 : Cover.Tree Split :=
  .cert (certificate4730)

theorem cell_2_20_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 20) coverCell125 = true := by
  tree_decide

/-- Cell 125: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 2, 2, 2, 4, 4, 4]`. -/
noncomputable def coverCell126 : Cover.Tree Split :=
  .cert (certificate4731)

theorem cell_2_21_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 21) coverCell126 = true := by
  tree_decide

/-- Cell 126: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 2, 2, 3, 4, 4, 3]`. -/
noncomputable def coverCell127 : Cover.Tree Split :=
  .cert (certificate4732)

theorem cell_2_22_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 22) coverCell127 = true := by
  tree_decide

/-- Cell 127: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 2, 3, 2, 4, 3, 4]`. -/
noncomputable def coverCell128 : Cover.Tree Split :=
  .cert (certificate4733)

theorem cell_2_23_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 23) coverCell128 = true := by
  tree_decide

/-- Cell 128: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 2, 3, 3, 4, 3, 3]`. -/
noncomputable def coverCell129 : Cover.Tree Split :=
  .cert (certificate4734)

theorem cell_2_24_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 24) coverCell129 = true := by
  tree_decide

/-- Cell 129: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 2, 4, 3, 4, 3, 2]`. -/
noncomputable def coverCell130 : Cover.Tree Split :=
  .cert (certificate4735)

theorem cell_2_25_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 25) coverCell130 = true := by
  tree_decide

/-- Cell 130: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 3, 2, 2, 3, 4, 4]`. -/
noncomputable def coverCell131 : Cover.Tree Split :=
  .cert (certificate4737)

theorem cell_2_26_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 26) coverCell131 = true := by
  tree_decide

/-- Cell 131: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 3, 2, 3, 3, 4, 3]`. -/
noncomputable def coverCell132 : Cover.Tree Split :=
  .cert (certificate4738)

theorem cell_2_27_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 27) coverCell132 = true := by
  tree_decide

/-- Cell 132: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 3, 3, 2, 3, 3, 4]`. -/
noncomputable def coverCell133 : Cover.Tree Split :=
  .cert (certificate4739)

theorem cell_2_28_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 28) coverCell133 = true := by
  tree_decide

/-- Cell 133: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 3, 3, 3, 3, 3, 3]`. -/
noncomputable def coverCell134 : Cover.Tree Split :=
  .cert (certificate4740)

theorem cell_2_29_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 29) coverCell134 = true := by
  tree_decide

/-- Cell 134: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 3, 4, 3, 3, 3, 2]`. -/
noncomputable def coverCell135 : Cover.Tree Split :=
  .cert (certificate4741)

theorem cell_2_30_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 30) coverCell135 = true := by
  tree_decide

/-- Cell 135: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 4, 3, 2, 3, 2, 4]`. -/
noncomputable def coverCell136 : Cover.Tree Split :=
  .cert (certificate4742)

theorem cell_2_31_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 31) coverCell136 = true := by
  tree_decide

/-- Cell 136: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 4, 3, 3, 3, 2, 3]`. -/
noncomputable def coverCell137 : Cover.Tree Split :=
  .cert (certificate4743)

theorem cell_2_32_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 32) coverCell137 = true := by
  tree_decide

/-- Cell 137: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 4, 4, 3, 3, 2, 2]`. -/
noncomputable def coverCell138 : Cover.Tree Split :=
  .cert (certificate4744)

theorem cell_2_33_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 33) coverCell138 = true := by
  tree_decide

/-- Cell 138: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 5, 4, 3, 3, 2, 1]`. -/
noncomputable def coverCell139 : Cover.Tree Split :=
  .cert (certificate4745)

theorem cell_2_34_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 34) coverCell139 = true := by
  tree_decide

/-- Cell 139: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [4, 3, 2, 2, 1, 4, 5]`. -/
noncomputable def coverCell140 : Cover.Tree Split :=
  .cert (certificate4746)

theorem cell_2_35_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 35) coverCell140 = true := by
  tree_decide

/-- Cell 140: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [4, 3, 2, 2, 2, 4, 4]`. -/
noncomputable def coverCell141 : Cover.Tree Split :=
  .cert (certificate4748)

theorem cell_2_36_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 36) coverCell141 = true := by
  tree_decide

/-- Cell 141: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [4, 3, 2, 3, 2, 4, 3]`. -/
noncomputable def coverCell142 : Cover.Tree Split :=
  .cert (certificate4749)

theorem cell_2_37_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 37) coverCell142 = true := by
  tree_decide

/-- Cell 142: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [4, 3, 3, 2, 1, 3, 5]`. -/
noncomputable def coverCell143 : Cover.Tree Split :=
  .cert (certificate4750)

theorem cell_2_38_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 38) coverCell143 = true := by
  tree_decide

/-- Cell 143: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [4, 3, 3, 2, 2, 3, 4]`. -/
noncomputable def coverCell144 : Cover.Tree Split :=
  .cert (certificate4751)

theorem cell_2_39_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 39) coverCell144 = true := by
  tree_decide

/-- Cell 144: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [4, 3, 3, 3, 2, 3, 3]`. -/
noncomputable def coverCell145 : Cover.Tree Split :=
  .cert (certificate4752)

theorem cell_2_40_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 40) coverCell145 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model
