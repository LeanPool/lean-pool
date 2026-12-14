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

/-! # Triangular two-top certificates, chunk 10 (2309 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Cell 210: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [1, 3, 5, 4, 3, 3, 2]`. -/
noncomputable def coverCell211 : Cover.Tree Split :=
  .cert (certificate4826)

theorem cell_4_2_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 2) coverCell211 = true := by
  tree_decide

/-- Cell 211: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [1, 4, 5, 4, 3, 2, 2]`. -/
noncomputable def coverCell212 : Cover.Tree Split :=
  .cert (certificate4827)

theorem cell_4_3_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 3) coverCell212 = true := by
  tree_decide

/-- Cell 212: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [1, 5, 5, 4, 3, 2, 1]`. -/
noncomputable def coverCell213 : Cover.Tree Split :=
  .cert (certificate4828)

theorem cell_4_4_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 4) coverCell213 = true := by
  tree_decide

/-- Cell 213: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 1, 1, 5, 5, 4, 3]`. -/
noncomputable def coverCell214 : Cover.Tree Split :=
  .cert (certificate4829)

theorem cell_4_5_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 5) coverCell214 = true := by
  tree_decide

/-- Cell 214: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 1, 2, 5, 4, 4, 3]`. -/
noncomputable def coverCell215 : Cover.Tree Split :=
  .cert (certificate4830)

theorem cell_4_6_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 6) coverCell215 = true := by
  tree_decide

/-- Cell 215: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 1, 3, 5, 4, 3, 3]`. -/
noncomputable def coverCell216 : Cover.Tree Split :=
  .cert (certificate4831)

theorem cell_4_7_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 7) coverCell216 = true := by
  tree_decide

/-- Cell 216: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 1, 4, 5, 4, 3, 2]`. -/
noncomputable def coverCell217 : Cover.Tree Split :=
  .cert (certificate4832)

theorem cell_4_8_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 8) coverCell217 = true := by
  tree_decide

/-- Cell 217: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 2, 1, 4, 5, 4, 3]`. -/
noncomputable def coverCell218 : Cover.Tree Split :=
  .cert (certificate4833)

theorem cell_4_9_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 9) coverCell218 = true := by
  tree_decide

/-- Cell 218: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 2, 2, 4, 4, 4, 3]`. -/
noncomputable def coverCell219 : Cover.Tree Split :=
  .cert (certificate4834)

theorem cell_4_10_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 10) coverCell219 = true := by
  tree_decide

/-- Cell 219: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 2, 3, 4, 4, 3, 3]`. -/
noncomputable def coverCell220 : Cover.Tree Split :=
  .cert (certificate4835)

theorem cell_4_11_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 11) coverCell220 = true := by
  tree_decide

/-- Cell 220: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 2, 4, 4, 4, 3, 2]`. -/
noncomputable def coverCell221 : Cover.Tree Split :=
  .cert (certificate4837)

theorem cell_4_12_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 12) coverCell221 = true := by
  tree_decide

/-- Cell 221: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 3, 2, 4, 3, 4, 3]`. -/
noncomputable def coverCell222 : Cover.Tree Split :=
  .cert (certificate4838)

theorem cell_4_13_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 13) coverCell222 = true := by
  tree_decide

/-- Cell 222: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [2, 3, 3, 4, 3, 3, 3]`. -/
noncomputable def coverCell223 : Cover.Tree Split :=
  .cert (certificate4839)

theorem cell_4_14_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 14) coverCell223 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model
