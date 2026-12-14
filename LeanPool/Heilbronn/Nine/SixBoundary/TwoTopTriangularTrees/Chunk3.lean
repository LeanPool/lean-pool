/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block30

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoTopTriangularModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Triangular two-top certificates, chunk 3 (2463 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Cell 66: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [2, 3, 3, 4, 3, 3, 3]`. -/
noncomputable def coverCell67 : Cover.Tree Split :=
  .cert (certificate4926)

theorem cell_1_14_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 14) coverCell67 = true := by
  tree_decide

/-- Cell 67: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [2, 3, 4, 4, 3, 3, 2]`. -/
noncomputable def coverCell68 : Cover.Tree Split :=
  .cert (certificate4927)

theorem cell_1_15_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 15) coverCell68 = true := by
  tree_decide

/-- Cell 68: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [2, 4, 3, 4, 3, 2, 3]`. -/
noncomputable def coverCell69 : Cover.Tree Split :=
  .cert (certificate4928)

theorem cell_1_16_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 16) coverCell69 = true := by
  tree_decide

/-- Cell 69: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [2, 4, 4, 4, 3, 2, 2]`. -/
noncomputable def coverCell70 : Cover.Tree Split :=
  .cert (certificate4929)

theorem cell_1_17_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 17) coverCell70 = true := by
  tree_decide

/-- Cell 70: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [2, 5, 4, 4, 3, 2, 1]`. -/
noncomputable def coverCell71 : Cover.Tree Split :=
  .cert (certificate4931)

theorem cell_1_18_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 18) coverCell71 = true := by
  tree_decide

/-- Cell 71: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 2, 1, 2, 5, 4, 4]`. -/
noncomputable def coverCell72 : Cover.Tree Split :=
  .cert (certificate4932)

theorem cell_1_19_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 19) coverCell72 = true := by
  tree_decide

/-- Cell 72: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 2, 1, 3, 5, 4, 3]`. -/
noncomputable def coverCell73 : Cover.Tree Split :=
  .cert (certificate4933)

theorem cell_1_20_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 20) coverCell73 = true := by
  tree_decide

/-- Cell 73: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 2, 2, 2, 4, 4, 4]`. -/
noncomputable def coverCell74 : Cover.Tree Split :=
  .cert (certificate4934)

theorem cell_1_21_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 21) coverCell74 = true := by
  tree_decide

/-- Cell 74: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 2, 2, 3, 4, 4, 3]`. -/
noncomputable def coverCell75 : Cover.Tree Split :=
  .cert (certificate4935)

theorem cell_1_22_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 22) coverCell75 = true := by
  tree_decide

/-- Cell 75: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 2, 3, 2, 4, 3, 4]`. -/
noncomputable def coverCell76 : Cover.Tree Split :=
  .cert (certificate4936)

theorem cell_1_23_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 23) coverCell76 = true := by
  tree_decide

/-- Cell 76: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 2, 3, 3, 4, 3, 3]`. -/
noncomputable def coverCell77 : Cover.Tree Split :=
  .cert (certificate4937)

theorem cell_1_24_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 24) coverCell77 = true := by
  tree_decide

/-- Cell 77: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 2, 4, 3, 4, 3, 2]`. -/
noncomputable def coverCell78 : Cover.Tree Split :=
  .cert (certificate4938)

theorem cell_1_25_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 25) coverCell78 = true := by
  tree_decide

/-- Cell 78: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 3, 2, 2, 3, 4, 4]`. -/
noncomputable def coverCell79 : Cover.Tree Split :=
  .cert (certificate4939)

theorem cell_1_26_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 26) coverCell79 = true := by
  tree_decide

/-- Cell 79: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 3, 2, 3, 3, 4, 3]`. -/
noncomputable def coverCell80 : Cover.Tree Split :=
  .cert (certificate4940)

theorem cell_1_27_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 27) coverCell80 = true := by
  tree_decide

/-- Cell 80: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 3, 3, 2, 3, 3, 4]`. -/
noncomputable def coverCell81 : Cover.Tree Split :=
  .cert (certificate4942)

theorem cell_1_28_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 28) coverCell81 = true := by
  tree_decide

/-- Cell 81: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 3, 3, 3, 3, 3, 3]`. -/
noncomputable def coverCell82 : Cover.Tree Split :=
  .cert (certificate4943)

theorem cell_1_29_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 29) coverCell82 = true := by
  tree_decide

/-- Cell 82: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 3, 4, 3, 3, 3, 2]`. -/
noncomputable def coverCell83 : Cover.Tree Split :=
  .cert (certificate4944)

theorem cell_1_30_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 30) coverCell83 = true := by
  tree_decide

/-- Cell 83: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 4, 3, 2, 3, 2, 4]`. -/
noncomputable def coverCell84 : Cover.Tree Split :=
  .cert (certificate4945)

theorem cell_1_31_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 31) coverCell84 = true := by
  tree_decide

/-- Cell 84: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 4, 3, 3, 3, 2, 3]`. -/
noncomputable def coverCell85 : Cover.Tree Split :=
  .cert (certificate4946)

theorem cell_1_32_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 32) coverCell85 = true := by
  tree_decide

/-- Cell 85: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 4, 4, 3, 3, 2, 2]`. -/
noncomputable def coverCell86 : Cover.Tree Split :=
  .cert (certificate4947)

theorem cell_1_33_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 33) coverCell86 = true := by
  tree_decide

/-- Cell 86: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [3, 5, 4, 3, 3, 2, 1]`. -/
noncomputable def coverCell87 : Cover.Tree Split :=
  .cert (certificate4948)

theorem cell_1_34_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 34) coverCell87 = true := by
  tree_decide

/-- Cell 87: `r(P) = [3, 2, 2, 1, 4, 5, 4]`, `r(Q) = [4, 3, 2, 2, 1, 4, 5]`. -/
noncomputable def coverCell88 : Cover.Tree Split :=
  .cert (certificate4949)

theorem cell_1_35_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 1 35) coverCell88 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model
