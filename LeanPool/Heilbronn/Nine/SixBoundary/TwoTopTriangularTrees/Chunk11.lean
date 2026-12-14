/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block30

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoTopTriangularModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Triangular two-top certificates, chunk 11 (2456 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Cell 223: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 3, 4, 4, 3, 3, 2]`. -/
noncomputable def cell_4_15 : Cover.Tree Split :=
  .cert (certificate4840)

theorem cell_4_15_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 15) cell_4_15 = true := by
  tree_decide

/-- Cell 224: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 4, 3, 4, 3, 2, 3]`. -/
noncomputable def cell_4_16 : Cover.Tree Split :=
  .cert (certificate4841)

theorem cell_4_16_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 16) cell_4_16 = true := by
  tree_decide

/-- Cell 225: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 4, 4, 4, 3, 2, 2]`. -/
noncomputable def cell_4_17 : Cover.Tree Split :=
  .cert (certificate4842)

theorem cell_4_17_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 17) cell_4_17 = true := by
  tree_decide

/-- Cell 226: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 5, 4, 4, 3, 2, 1]`. -/
noncomputable def cell_4_18 : Cover.Tree Split :=
  .cert (certificate4843)

theorem cell_4_18_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 18) cell_4_18 = true := by
  tree_decide

/-- Cell 227: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 2, 1, 2, 5, 4, 4]`. -/
noncomputable def cell_4_19 : Cover.Tree Split :=
  .cert (certificate4844)

theorem cell_4_19_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 19) cell_4_19 = true := by
  tree_decide

/-- Cell 228: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 2, 1, 3, 5, 4, 3]`. -/
noncomputable def cell_4_20 : Cover.Tree Split :=
  .cert (certificate4845)

theorem cell_4_20_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 20) cell_4_20 = true := by
  tree_decide

/-- Cell 229: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 2, 2, 2, 4, 4, 4]`. -/
noncomputable def cell_4_21 : Cover.Tree Split :=
  .cert (certificate4846)

theorem cell_4_21_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 21) cell_4_21 = true := by
  tree_decide

/-- Cell 230: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 2, 2, 3, 4, 4, 3]`. -/
noncomputable def cell_4_22 : Cover.Tree Split :=
  .node (.tri 2 7 8) [.cert (certificate4848), .cert (certificate4849)]

theorem cell_4_22_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 22) cell_4_22 = true := by
  tree_decide

/-- Cell 231: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 2, 3, 2, 4, 3, 4]`. -/
noncomputable def cell_4_23 : Cover.Tree Split :=
  .cert (certificate4850)

theorem cell_4_23_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 23) cell_4_23 = true := by
  tree_decide

/-- Cell 232: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 2, 3, 3, 4, 3, 3]`. -/
noncomputable def cell_4_24 : Cover.Tree Split :=
  .cert (certificate4851)

theorem cell_4_24_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 24) cell_4_24 = true := by
  tree_decide

/-- Cell 233: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 2, 4, 3, 4, 3, 2]`. -/
noncomputable def cell_4_25 : Cover.Tree Split :=
  .cert (certificate4852)

theorem cell_4_25_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 25) cell_4_25 = true := by
  tree_decide

/-- Cell 234: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 3, 2, 2, 3, 4, 4]`. -/
noncomputable def cell_4_26 : Cover.Tree Split :=
  .cert (certificate4853)

theorem cell_4_26_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 26) cell_4_26 = true := by
  tree_decide

/-- Cell 235: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 3, 2, 3, 3, 4, 3]`. -/
noncomputable def cell_4_27 : Cover.Tree Split :=
  .cert (certificate4854)

theorem cell_4_27_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 27) cell_4_27 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model
