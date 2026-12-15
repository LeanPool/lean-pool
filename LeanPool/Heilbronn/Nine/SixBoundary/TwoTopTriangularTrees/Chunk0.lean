/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block29
public import LeanPool.Heilbronn.Nine.CertificateData.Block30

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoTopTriangularModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Triangular two-top certificates, chunk 0 (2478 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Cell 0: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [1, 1, 5, 5, 4, 3, 2]`. -/
noncomputable def coverCell1 : Cover.Tree Split :=
  .cert (certificate4701)

theorem cell_0_0_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 0) coverCell1 = true := by
  tree_decide

/-- Cell 1: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [1, 2, 5, 4, 4, 3, 2]`. -/
noncomputable def coverCell2 : Cover.Tree Split :=
  .cert (certificate4702)

theorem cell_0_1_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 1) coverCell2 = true := by
  tree_decide

/-- Cell 2: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [1, 3, 5, 4, 3, 3, 2]`. -/
noncomputable def coverCell3 : Cover.Tree Split :=
  .cert (certificate4813)

theorem cell_0_2_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 2) coverCell3 = true := by
  tree_decide

/-- Cell 3: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [1, 4, 5, 4, 3, 2, 2]`. -/
noncomputable def coverCell4 : Cover.Tree Split :=
  .cert (certificate4886)

theorem cell_0_3_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 3) coverCell4 = true := by
  tree_decide

/-- Cell 4: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [1, 5, 5, 4, 3, 2, 1]`. -/
noncomputable def coverCell5 : Cover.Tree Split :=
  .cert (certificate4897)

theorem cell_0_4_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 4) coverCell5 = true := by
  tree_decide

/-- Cell 5: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 1, 1, 5, 5, 4, 3]`. -/
noncomputable def coverCell6 : Cover.Tree Split :=
  .cert (certificate4908)

theorem cell_0_5_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 5) coverCell6 = true := by
  tree_decide

/-- Cell 6: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 1, 2, 5, 4, 4, 3]`. -/
noncomputable def coverCell7 : Cover.Tree Split :=
  .cert (certificate4919)

theorem cell_0_6_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 6) coverCell7 = true := by
  tree_decide

/-- Cell 7: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 1, 3, 5, 4, 3, 3]`. -/
noncomputable def coverCell8 : Cover.Tree Split :=
  .cert (certificate4930)

theorem cell_0_7_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 7) coverCell8 = true := by
  tree_decide

/-- Cell 8: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 1, 4, 5, 4, 3, 2]`. -/
noncomputable def coverCell9 : Cover.Tree Split :=
  .cert (certificate4941)

theorem cell_0_8_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 8) coverCell9 = true := by
  tree_decide

/-- Cell 9: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 2, 1, 4, 5, 4, 3]`. -/
noncomputable def coverCell10 : Cover.Tree Split :=
  .cert (certificate4952)

theorem cell_0_9_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 9) coverCell10 = true := by
  tree_decide

/-- Cell 10: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 2, 2, 4, 4, 4, 3]`. -/
noncomputable def coverCell11 : Cover.Tree Split :=
  .cert (certificate4703)

theorem cell_0_10_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 10) coverCell11 = true := by
  tree_decide

/-- Cell 11: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 2, 3, 4, 4, 3, 3]`. -/
noncomputable def coverCell12 : Cover.Tree Split :=
  .cert (certificate4714)

theorem cell_0_11_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 11) coverCell12 = true := by
  tree_decide

/-- Cell 12: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 2, 4, 4, 4, 3, 2]`. -/
noncomputable def coverCell13 : Cover.Tree Split :=
  .cert (certificate4725)

theorem cell_0_12_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 12) coverCell13 = true := by
  tree_decide

/-- Cell 13: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 3, 2, 4, 3, 4, 3]`. -/
noncomputable def coverCell14 : Cover.Tree Split :=
  .cert (certificate4736)

theorem cell_0_13_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 13) coverCell14 = true := by
  tree_decide

/-- Cell 14: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 3, 3, 4, 3, 3, 3]`. -/
noncomputable def coverCell15 : Cover.Tree Split :=
  .cert (certificate4747)

theorem cell_0_14_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 14) coverCell15 = true := by
  tree_decide

/-- Cell 15: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 3, 4, 4, 3, 3, 2]`. -/
noncomputable def coverCell16 : Cover.Tree Split :=
  .cert (certificate4758)

theorem cell_0_15_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 15) coverCell16 = true := by
  tree_decide

/-- Cell 16: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 4, 3, 4, 3, 2, 3]`. -/
noncomputable def coverCell17 : Cover.Tree Split :=
  .cert (certificate4769)

theorem cell_0_16_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 16) coverCell17 = true := by
  tree_decide

/-- Cell 17: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 4, 4, 4, 3, 2, 2]`. -/
noncomputable def coverCell18 : Cover.Tree Split :=
  .cert (certificate4780)

theorem cell_0_17_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 17) coverCell18 = true := by
  tree_decide

/-- Cell 18: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [2, 5, 4, 4, 3, 2, 1]`. -/
noncomputable def coverCell19 : Cover.Tree Split :=
  .cert (certificate4791)

theorem cell_0_18_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 18) coverCell19 = true := by
  tree_decide

/-- Cell 19: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [3, 2, 1, 2, 5, 4, 4]`. -/
noncomputable def coverCell20 : Cover.Tree Split :=
  .cert (certificate4802)

theorem cell_0_19_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 19) coverCell20 = true := by
  tree_decide

/-- Cell 20: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [3, 2, 1, 3, 5, 4, 3]`. -/
noncomputable def coverCell21 : Cover.Tree Split :=
  .cert (certificate4814)

theorem cell_0_20_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 20) coverCell21 = true := by
  tree_decide

/-- Cell 21: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [3, 2, 2, 2, 4, 4, 4]`. -/
noncomputable def coverCell22 : Cover.Tree Split :=
  .cert (certificate4825)

theorem cell_0_21_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 21) coverCell22 = true := by
  tree_decide

/-- Cell 22: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [3, 2, 2, 3, 4, 4, 3]`. -/
noncomputable def coverCell23 : Cover.Tree Split :=
  .cert (certificate4836)

theorem cell_0_22_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 22) coverCell23 = true := by
  tree_decide

/-- Cell 23: `r(P) = [3, 2, 1, 1, 5, 5, 4]`, `r(Q) = [3, 2, 3, 2, 4, 3, 4]`. -/
noncomputable def coverCell24 : Cover.Tree Split :=
  .cert (certificate4847)

theorem cell_0_23_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 0 23) coverCell24 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model
