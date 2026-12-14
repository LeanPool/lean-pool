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

/-! # Triangular two-top certificates, chunk 12 (1996 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Cell 236: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 3, 3, 2, 3, 3, 4]`. -/
noncomputable def coverCell237 : Cover.Tree Split :=
  .cert (certificate4855)

theorem cell_4_28_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 28) coverCell237 = true := by
  tree_decide

/-- Cell 237: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 3, 3, 3, 3, 3, 3]`. -/
noncomputable def coverCell238 : Cover.Tree Split :=
  .cert (certificate4856)

theorem cell_4_29_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 29) coverCell238 = true := by
  tree_decide

/-- Cell 238: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 3, 4, 3, 3, 3, 2]`. -/
noncomputable def coverCell239 : Cover.Tree Split :=
  .node (.tri 1 7 8) [.cert (certificate4857), .cert (certificate4858)]

theorem cell_4_30_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 30) coverCell239 = true := by
  tree_decide

/-- Cell 239: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 4, 3, 2, 3, 2, 4]`. -/
noncomputable def coverCell240 : Cover.Tree Split :=
  .cert (certificate4859)

theorem cell_4_31_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 31) coverCell240 = true := by
  tree_decide

/-- Cell 240: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 4, 3, 3, 3, 2, 3]`. -/
noncomputable def coverCell241 : Cover.Tree Split :=
  .cert (certificate4861)

theorem cell_4_32_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 32) coverCell241 = true := by
  tree_decide

/-- Cell 241: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 4, 4, 3, 3, 2, 2]`. -/
noncomputable def coverCell242 : Cover.Tree Split :=
  .cert (certificate4862)

theorem cell_4_33_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 33) coverCell242 = true := by
  tree_decide

/-- Cell 242: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [3, 5, 4, 3, 3, 2, 1]`. -/
noncomputable def coverCell243 : Cover.Tree Split :=
  .cert (certificate4863)

theorem cell_4_34_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 34) coverCell243 = true := by
  tree_decide

/-- Cell 243: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [4, 3, 2, 2, 1, 4, 5]`. -/
noncomputable def coverCell244 : Cover.Tree Split :=
  .cert (certificate4864)

theorem cell_4_35_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 35) coverCell244 = true := by
  tree_decide

/-- Cell 244: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [4, 3, 2, 2, 2, 4, 4]`. -/
noncomputable def coverCell245 : Cover.Tree Split :=
  .cert (certificate4865)

theorem cell_4_36_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 36) coverCell245 = true := by
  tree_decide

/-- Cell 245: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [4, 3, 2, 3, 2, 4, 3]`. -/
noncomputable def coverCell246 : Cover.Tree Split :=
  .cert (certificate4866)

theorem cell_4_37_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 37) coverCell246 = true := by
  tree_decide

/-- Cell 246: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [4, 3, 3, 2, 1, 3, 5]`. -/
noncomputable def coverCell247 : Cover.Tree Split :=
  .cert (certificate4867)

theorem cell_4_38_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 38) coverCell247 = true := by
  tree_decide

/-- Cell 247: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [4, 3, 3, 2, 2, 3, 4]`. -/
noncomputable def coverCell248 : Cover.Tree Split :=
  .cert (certificate4868)

theorem cell_4_39_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 39) coverCell248 = true := by
  tree_decide

/-- Cell 248: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [4, 3, 3, 3, 2, 3, 3]`. -/
noncomputable def coverCell249 : Cover.Tree Split :=
  .cert (certificate4869)

theorem cell_4_40_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 40) coverCell249 = true := by
  tree_decide

/-- Cell 249: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [4, 3, 4, 3, 2, 3, 2]`. -/
noncomputable def coverCell250 : Cover.Tree Split :=
  .cert (certificate4870)

theorem cell_4_41_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 41) coverCell250 = true := by
  tree_decide

/-- Cell 250: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [4, 4, 3, 2, 1, 2, 5]`. -/
noncomputable def coverCell251 : Cover.Tree Split :=
  .cert (certificate4872)

theorem cell_4_42_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 42) coverCell251 = true := by
  tree_decide

/-- Cell 251: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [4, 4, 3, 2, 2, 2, 4]`. -/
noncomputable def coverCell252 : Cover.Tree Split :=
  .cert (certificate4873)

theorem cell_4_43_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 43) coverCell252 = true := by
  tree_decide

/-- Cell 252: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [4, 4, 3, 3, 2, 2, 3]`. -/
noncomputable def coverCell253 : Cover.Tree Split :=
  .cert (certificate4874)

theorem cell_4_44_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 44) coverCell253 = true := by
  tree_decide

/-- Cell 253: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [4, 4, 4, 3, 2, 2, 2]`. -/
noncomputable def coverCell254 : Cover.Tree Split :=
  .cert (certificate4875)

theorem cell_4_45_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 45) coverCell254 = true := by
  tree_decide

/-- Cell 254: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [4, 5, 4, 3, 2, 2, 1]`. -/
noncomputable def coverCell255 : Cover.Tree Split :=
  .cert (certificate4876)

theorem cell_4_46_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 46) coverCell255 = true := by
  tree_decide

/-- Cell 255: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [5, 4, 3, 2, 1, 1, 5]`. -/
noncomputable def coverCell256 : Cover.Tree Split :=
  .cert (certificate4877)

theorem cell_4_47_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 47) coverCell256 = true := by
  tree_decide

/-- Cell 256: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [5, 4, 3, 2, 2, 1, 4]`. -/
noncomputable def coverCell257 : Cover.Tree Split :=
  .cert (certificate4878)

theorem cell_4_48_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 48) coverCell257 = true := by
  tree_decide

/-- Cell 257: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [5, 4, 3, 3, 2, 1, 3]`. -/
noncomputable def coverCell258 : Cover.Tree Split :=
  .cert (certificate4879)

theorem cell_4_49_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 49) coverCell258 = true := by
  tree_decide

/-- Cell 258: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [5, 4, 4, 3, 2, 1, 2]`. -/
noncomputable def coverCell259 : Cover.Tree Split :=
  .cert (certificate4880)

theorem cell_4_50_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 50) coverCell259 = true := by
  tree_decide

/-- Cell 259: `r(P) = [4, 3, 2, 1, 2, 5, 4]`, `r(Q) = [5, 5, 4, 3, 2, 1, 1]`. -/
noncomputable def coverCell260 : Cover.Tree Split :=
  .cert (certificate4881)

theorem cell_4_51_ok : checkTree (pkg.spec Pkg.noClosed) (cellFacts 4 51) coverCell260 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopTriangular.Model
