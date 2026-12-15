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

/-! # Triangular two-top certificates, chunk 5 (2436 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Cell 104: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [1, 1, 5, 5, 4, 3, 2]`. -/
noncomputable def coverCell105 : Cover.Tree Split :=
  .cert (certificate4708)

theorem cell_2_0_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 0) coverCell105 = true := by
  tree_decide

/-- Cell 105: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [1, 2, 5, 4, 4, 3, 2]`. -/
noncomputable def coverCell106 : Cover.Tree Split :=
  .cert (certificate4709)

theorem cell_2_1_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 1) coverCell106 = true := by
  tree_decide

/-- Cell 106: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [1, 3, 5, 4, 3, 3, 2]`. -/
noncomputable def coverCell107 : Cover.Tree Split :=
  .cert (certificate4710)

theorem cell_2_2_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 2) coverCell107 = true := by
  tree_decide

/-- Cell 107: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [1, 4, 5, 4, 3, 2, 2]`. -/
noncomputable def coverCell108 : Cover.Tree Split :=
  .cert (certificate4711)

theorem cell_2_3_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 3) coverCell108 = true := by
  tree_decide

/-- Cell 108: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [1, 5, 5, 4, 3, 2, 1]`. -/
noncomputable def coverCell109 : Cover.Tree Split :=
  .cert (certificate4712)

theorem cell_2_4_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 4) coverCell109 = true := by
  tree_decide

/-- Cell 109: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 1, 1, 5, 5, 4, 3]`. -/
noncomputable def coverCell110 : Cover.Tree Split :=
  .cert (certificate4713)

theorem cell_2_5_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 5) coverCell110 = true := by
  tree_decide

/-- Cell 110: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 1, 2, 5, 4, 4, 3]`. -/
noncomputable def coverCell111 : Cover.Tree Split :=
  .cert (certificate4715)

theorem cell_2_6_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 6) coverCell111 = true := by
  tree_decide

/-- Cell 111: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 1, 3, 5, 4, 3, 3]`. -/
noncomputable def coverCell112 : Cover.Tree Split :=
  .cert (certificate4716)

theorem cell_2_7_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 7) coverCell112 = true := by
  tree_decide

/-- Cell 112: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 1, 4, 5, 4, 3, 2]`. -/
noncomputable def coverCell113 : Cover.Tree Split :=
  .cert (certificate4717)

theorem cell_2_8_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 8) coverCell113 = true := by
  tree_decide

/-- Cell 113: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 2, 1, 4, 5, 4, 3]`. -/
noncomputable def coverCell114 : Cover.Tree Split :=
  .cert (certificate4718)

theorem cell_2_9_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 9) coverCell114 = true := by
  tree_decide

/-- Cell 114: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 2, 2, 4, 4, 4, 3]`. -/
noncomputable def coverCell115 : Cover.Tree Split :=
  .cert (certificate4719)

theorem cell_2_10_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 10) coverCell115 = true := by
  tree_decide

/-- Cell 115: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 2, 3, 4, 4, 3, 3]`. -/
noncomputable def coverCell116 : Cover.Tree Split :=
  .cert (certificate4720)

theorem cell_2_11_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 11) coverCell116 = true := by
  tree_decide

/-- Cell 116: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 2, 4, 4, 4, 3, 2]`. -/
noncomputable def coverCell117 : Cover.Tree Split :=
  .cert (certificate4721)

theorem cell_2_12_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 12) coverCell117 = true := by
  tree_decide

/-- Cell 117: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 3, 2, 4, 3, 4, 3]`. -/
noncomputable def coverCell118 : Cover.Tree Split :=
  .cert (certificate4722)

theorem cell_2_13_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 13) coverCell118 = true := by
  tree_decide

/-- Cell 118: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 3, 3, 4, 3, 3, 3]`. -/
noncomputable def coverCell119 : Cover.Tree Split :=
  .cert (certificate4723)

theorem cell_2_14_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 14) coverCell119 = true := by
  tree_decide

/-- Cell 119: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 3, 4, 4, 3, 3, 2]`. -/
noncomputable def coverCell120 : Cover.Tree Split :=
  .cert (certificate4724)

theorem cell_2_15_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 15) coverCell120 = true := by
  tree_decide

/-- Cell 120: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 4, 3, 4, 3, 2, 3]`. -/
noncomputable def coverCell121 : Cover.Tree Split :=
  .cert (certificate4726)

theorem cell_2_16_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 16) coverCell121 = true := by
  tree_decide

/-- Cell 121: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 4, 4, 4, 3, 2, 2]`. -/
noncomputable def coverCell122 : Cover.Tree Split :=
  .cert (certificate4727)

theorem cell_2_17_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 17) coverCell122 = true := by
  tree_decide

/-- Cell 122: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [2, 5, 4, 4, 3, 2, 1]`. -/
noncomputable def coverCell123 : Cover.Tree Split :=
  .cert (certificate4728)

theorem cell_2_18_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 18) coverCell123 = true := by
  tree_decide

/-- Cell 123: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [3, 2, 1, 2, 5, 4, 4]`. -/
noncomputable def coverCell124 : Cover.Tree Split :=
  .cert (certificate4729)

theorem cell_2_19_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 19) coverCell124 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model
