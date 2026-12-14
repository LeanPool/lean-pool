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

/-! # Triangular two-top certificates, chunk 8 (2405 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Cell 163: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 1, 3, 5, 4, 3, 3]`. -/
noncomputable def coverCell164 : Cover.Tree Split :=
  .cert (certificate4773)

theorem cell_3_7_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 7) coverCell164 = true := by
  tree_decide

/-- Cell 164: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 1, 4, 5, 4, 3, 2]`. -/
noncomputable def coverCell165 : Cover.Tree Split :=
  .cert (certificate4774)

theorem cell_3_8_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 8) coverCell165 = true := by
  tree_decide

/-- Cell 165: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 2, 1, 4, 5, 4, 3]`. -/
noncomputable def coverCell166 : Cover.Tree Split :=
  .cert (certificate4775)

theorem cell_3_9_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 9) coverCell166 = true := by
  tree_decide

/-- Cell 166: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 2, 2, 4, 4, 4, 3]`. -/
noncomputable def coverCell167 : Cover.Tree Split :=
  .cert (certificate4776)

theorem cell_3_10_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 10) coverCell167 = true := by
  tree_decide

/-- Cell 167: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 2, 3, 4, 4, 3, 3]`. -/
noncomputable def coverCell168 : Cover.Tree Split :=
  .cert (certificate4777)

theorem cell_3_11_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 11) coverCell168 = true := by
  tree_decide

/-- Cell 168: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 2, 4, 4, 4, 3, 2]`. -/
noncomputable def coverCell169 : Cover.Tree Split :=
  .cert (certificate4778)

theorem cell_3_12_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 12) coverCell169 = true := by
  tree_decide

/-- Cell 169: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 3, 2, 4, 3, 4, 3]`. -/
noncomputable def coverCell170 : Cover.Tree Split :=
  .cert (certificate4779)

theorem cell_3_13_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 13) coverCell170 = true := by
  tree_decide

/-- Cell 170: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 3, 3, 4, 3, 3, 3]`. -/
noncomputable def coverCell171 : Cover.Tree Split :=
  .cert (certificate4781)

theorem cell_3_14_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 14) coverCell171 = true := by
  tree_decide

/-- Cell 171: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 3, 4, 4, 3, 3, 2]`. -/
noncomputable def coverCell172 : Cover.Tree Split :=
  .cert (certificate4782)

theorem cell_3_15_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 15) coverCell172 = true := by
  tree_decide

/-- Cell 172: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 4, 3, 4, 3, 2, 3]`. -/
noncomputable def coverCell173 : Cover.Tree Split :=
  .cert (certificate4783)

theorem cell_3_16_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 16) coverCell173 = true := by
  tree_decide

/-- Cell 173: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 4, 4, 4, 3, 2, 2]`. -/
noncomputable def coverCell174 : Cover.Tree Split :=
  .cert (certificate4784)

theorem cell_3_17_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 17) coverCell174 = true := by
  tree_decide

/-- Cell 174: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [2, 5, 4, 4, 3, 2, 1]`. -/
noncomputable def coverCell175 : Cover.Tree Split :=
  .cert (certificate4785)

theorem cell_3_18_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 18) coverCell175 = true := by
  tree_decide

/-- Cell 175: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [3, 2, 1, 2, 5, 4, 4]`. -/
noncomputable def coverCell176 : Cover.Tree Split :=
  .cert (certificate4786)

theorem cell_3_19_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 19) coverCell176 = true := by
  tree_decide

/-- Cell 176: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [3, 2, 1, 3, 5, 4, 3]`. -/
noncomputable def coverCell177 : Cover.Tree Split :=
  .cert (certificate4787)

theorem cell_3_20_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 20) coverCell177 = true := by
  tree_decide

/-- Cell 177: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [3, 2, 2, 2, 4, 4, 4]`. -/
noncomputable def coverCell178 : Cover.Tree Split :=
  .cert (certificate4788)

theorem cell_3_21_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 21) coverCell178 = true := by
  tree_decide

/-- Cell 178: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [3, 2, 2, 3, 4, 4, 3]`. -/
noncomputable def coverCell179 : Cover.Tree Split :=
  .cert (certificate4789)

theorem cell_3_22_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 22) coverCell179 = true := by
  tree_decide

/-- Cell 179: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [3, 2, 3, 2, 4, 3, 4]`. -/
noncomputable def coverCell180 : Cover.Tree Split :=
  .cert (certificate4790)

theorem cell_3_23_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 23) coverCell180 = true := by
  tree_decide

/-- Cell 180: `r(P) = [4, 3, 2, 1, 1, 5, 5]`, `r(Q) = [3, 2, 3, 3, 4, 3, 3]`. -/
noncomputable def coverCell181 : Cover.Tree Split :=
  .cert (certificate4792)

theorem cell_3_24_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 3 24) coverCell181 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model
