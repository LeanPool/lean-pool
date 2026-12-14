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

/-! # Triangular two-top certificates, chunk 7 (2452 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Cell 145: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [4, 3, 4, 3, 2, 3, 2]`. -/
noncomputable def coverCell146 : Cover.Tree Split :=
  .cert (certificate4753)

theorem cell_2_41_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 41) coverCell146 = true := by
  tree_decide

/-- Cell 146: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [4, 4, 3, 2, 1, 2, 5]`. -/
noncomputable def coverCell147 : Cover.Tree Split :=
  .cert (certificate4754)

theorem cell_2_42_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 42) coverCell147 = true := by
  tree_decide

/-- Cell 147: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [4, 4, 3, 2, 2, 2, 4]`. -/
noncomputable def coverCell148 : Cover.Tree Split :=
  .cert (certificate4755)

theorem cell_2_43_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 43) coverCell148 = true := by
  tree_decide

/-- Cell 148: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [4, 4, 3, 3, 2, 2, 3]`. -/
noncomputable def coverCell149 : Cover.Tree Split :=
  .cert (certificate4756)

theorem cell_2_44_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 44) coverCell149 = true := by
  tree_decide

/-- Cell 149: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [4, 4, 4, 3, 2, 2, 2]`. -/
noncomputable def coverCell150 : Cover.Tree Split :=
  .cert (certificate4757)

theorem cell_2_45_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 45) coverCell150 = true := by
  tree_decide

/-- Cell 150: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [4, 5, 4, 3, 2, 2, 1]`. -/
noncomputable def coverCell151 : Cover.Tree Split :=
  .cert (certificate4759)

theorem cell_2_46_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 46) coverCell151 = true := by
  tree_decide

/-- Cell 151: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [5, 4, 3, 2, 1, 1, 5]`. -/
noncomputable def coverCell152 : Cover.Tree Split :=
  .cert (certificate4760)

theorem cell_2_47_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 47) coverCell152 = true := by
  tree_decide

/-- Cell 152: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [5, 4, 3, 2, 2, 1, 4]`. -/
noncomputable def coverCell153 : Cover.Tree Split :=
  .cert (certificate4761)

theorem cell_2_48_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 48) coverCell153 = true := by
  tree_decide

/-- Cell 153: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [5, 4, 3, 3, 2, 1, 3]`. -/
noncomputable def coverCell154 : Cover.Tree Split :=
  .cert (certificate4762)

theorem cell_2_49_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 49) coverCell154 = true := by
  tree_decide

/-- Cell 154: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [5, 4, 4, 3, 2, 1, 2]`. -/
noncomputable def coverCell155 : Cover.Tree Split :=
  .cert (certificate4763)

theorem cell_2_50_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 50) coverCell155 = true := by
  tree_decide

/-- Cell 155: `r(P) = [3, 3, 2, 1, 3, 5, 4]`, `r(Q) = [5, 5, 4, 3, 2, 1, 1]`. -/
noncomputable def coverCell156 : Cover.Tree Split :=
  .cert (certificate4764)

theorem cell_2_51_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 2 51) coverCell156 = true := by
  tree_decide

/-- Cell 156: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [1, 1, 5, 5, 4, 3, 2]`. -/
noncomputable def coverCell157 : Cover.Tree Split :=
  .cert (certificate4765)

theorem cell_3_0_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 0) coverCell157 = true := by
  tree_decide

/-- Cell 157: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [1, 2, 5, 4, 4, 3, 2]`. -/
noncomputable def coverCell158 : Cover.Tree Split :=
  .cert (certificate4766)

theorem cell_3_1_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 1) coverCell158 = true := by
  tree_decide

/-- Cell 158: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [1, 3, 5, 4, 3, 3, 2]`. -/
noncomputable def coverCell159 : Cover.Tree Split :=
  .cert (certificate4767)

theorem cell_3_2_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 2) coverCell159 = true := by
  tree_decide

/-- Cell 159: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [1, 4, 5, 4, 3, 2, 2]`. -/
noncomputable def coverCell160 : Cover.Tree Split :=
  .cert (certificate4768)

theorem cell_3_3_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 3) coverCell160 = true := by
  tree_decide

/-- Cell 160: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [1, 5, 5, 4, 3, 2, 1]`. -/
noncomputable def coverCell161 : Cover.Tree Split :=
  .cert (certificate4770)

theorem cell_3_4_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 4) coverCell161 = true := by
  tree_decide

/-- Cell 161: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 1, 1, 5, 5, 4, 3]`. -/
noncomputable def coverCell162 : Cover.Tree Split :=
  .cert (certificate4771)

theorem cell_3_5_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 5) coverCell162 = true := by
  tree_decide

/-- Cell 162: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 1, 2, 5, 4, 4, 3]`. -/
noncomputable def coverCell163 : Cover.Tree Split :=
  .cert (certificate4772)

theorem cell_3_6_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 6) coverCell163 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model
