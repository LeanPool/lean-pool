/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block20
public import LeanPool.Heilbronn.Nine.CertificateData.Block21

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 2

The cell trees of 19 base pairs (2446 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 30, words [1, 5]. -/
noncomputable def coverTree88 : Cover.Tree Split :=
  .cert (certificate3654)

theorem tree2_0_ok : checkTree (spec 1 5) [] coverTree88 = true := by
  tree_decide

/-- The cell tree of the base pair 31, words [1, 6]. -/
noncomputable def coverTree89 : Cover.Tree Split :=
  .cert (certificate3655)

theorem tree2_1_ok : checkTree (spec 1 6) [] coverTree89 = true := by
  tree_decide

/-- The cell tree of the base pair 32, words [1, 7]. -/
noncomputable def coverTree90 : Cover.Tree Split :=
  .cert (certificate3656)

theorem tree2_2_ok : checkTree (spec 1 7) [] coverTree90 = true := by
  tree_decide

/-- The cell tree of the base pair 33, words [1, 9]. -/
noncomputable def coverTree91 : Cover.Tree Split :=
  .cert (certificate3657)

theorem tree2_3_ok : checkTree (spec 1 9) [] coverTree91 = true := by
  tree_decide

/-- The cell tree of the base pair 34, words [1, 10]. -/
noncomputable def coverTree92 : Cover.Tree Split :=
  .cert (certificate3658)

theorem tree2_4_ok : checkTree (spec 1 10) [] coverTree92 = true := by
  tree_decide

/-- The cell tree of the base pair 35, words [1, 11]. -/
noncomputable def coverTree93 : Cover.Tree Split :=
  .cert (certificate3659)

theorem tree2_5_ok : checkTree (spec 1 11) [] coverTree93 = true := by
  tree_decide

/-- The cell tree of the base pair 36, words [1, 13]. -/
noncomputable def coverTree94 : Cover.Tree Split :=
  .cert (certificate3660)

theorem tree2_6_ok : checkTree (spec 1 13) [] coverTree94 = true := by
  tree_decide

/-- The cell tree of the base pair 37, words [1, 14]. -/
noncomputable def coverTree95 : Cover.Tree Split :=
  .cert (certificate3661)

theorem tree2_7_ok : checkTree (spec 1 14) [] coverTree95 = true := by
  tree_decide

/-- The cell tree of the base pair 38, words [1, 16]. -/
noncomputable def coverTree96 : Cover.Tree Split :=
  .cert (certificate3662)

theorem tree2_8_ok : checkTree (spec 1 16) [] coverTree96 = true := by
  tree_decide

/-- The cell tree of the base pair 39, words [1, 19]. -/
noncomputable def coverTree97 : Cover.Tree Split :=
  .cert (certificate3663)

theorem tree2_9_ok : checkTree (spec 1 19) [] coverTree97 = true := by
  tree_decide

/-- The cell tree of the base pair 40, words [1, 20]. -/
noncomputable def coverTree98 : Cover.Tree Split :=
  .cert (certificate3664)

theorem tree2_10_ok : checkTree (spec 1 20) [] coverTree98 = true := by
  tree_decide

/-- The cell tree of the base pair 41, words [1, 21]. -/
noncomputable def coverTree99 : Cover.Tree Split :=
  .cert (certificate3665)

theorem tree2_11_ok : checkTree (spec 1 21) [] coverTree99 = true := by
  tree_decide

/-- The cell tree of the base pair 42, words [1, 22]. -/
noncomputable def coverTree100 : Cover.Tree Split :=
  .cert (certificate3666)

theorem tree2_12_ok : checkTree (spec 1 22) [] coverTree100 = true := by
  tree_decide

/-- The cell tree of the base pair 43, words [1, 23]. -/
noncomputable def coverTree101 : Cover.Tree Split :=
  .cert (certificate3667)

theorem tree2_13_ok : checkTree (spec 1 23) [] coverTree101 = true := by
  tree_decide

/-- The cell tree of the base pair 44, words [1, 24]. -/
noncomputable def coverTree102 : Cover.Tree Split :=
  .cert (certificate3668)

theorem tree2_14_ok : checkTree (spec 1 24) [] coverTree102 = true := by
  tree_decide

/-- The cell tree of the base pair 45, words [1, 26]. -/
noncomputable def coverTree103 : Cover.Tree Split :=
  .cert (certificate3669)

theorem tree2_15_ok : checkTree (spec 1 26) [] coverTree103 = true := by
  tree_decide

/-- The cell tree of the base pair 46, words [1, 27]. -/
noncomputable def coverTree104 : Cover.Tree Split :=
  .cert (certificate3670)

theorem tree2_16_ok : checkTree (spec 1 27) [] coverTree104 = true := by
  tree_decide

/-- The cell tree of the base pair 47, words [1, 28]. -/
noncomputable def coverTree105 : Cover.Tree Split :=
  .cert (certificate3671)

theorem tree2_17_ok : checkTree (spec 1 28) [] coverTree105 = true := by
  tree_decide

/-- The cell tree of the base pair 48, words [1, 29]. -/
noncomputable def coverTree106 : Cover.Tree Split :=
  .cert (certificate3672)

theorem tree2_18_ok : checkTree (spec 1 29) [] coverTree106 = true := by
  tree_decide

/-- The base pairs of chunk 2 with their trees. -/
noncomputable def chunk2 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((1, 5), coverTree88),
    ((1, 6), coverTree89),
    ((1, 7), coverTree90),
    ((1, 9), coverTree91),
    ((1, 10), coverTree92),
    ((1, 11), coverTree93),
    ((1, 13), coverTree94),
    ((1, 14), coverTree95),
    ((1, 16), coverTree96),
    ((1, 19), coverTree97),
    ((1, 20), coverTree98),
    ((1, 21), coverTree99),
    ((1, 22), coverTree100),
    ((1, 23), coverTree101),
    ((1, 24), coverTree102),
    ((1, 26), coverTree103),
    ((1, 27), coverTree104),
    ((1, 28), coverTree105),
    ((1, 29), coverTree106)]

theorem chunk2_ok :
    chunk2.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk2, List.all_cons, List.all_nil, tree2_0_ok, tree2_1_ok, tree2_2_ok, tree2_3_ok,
      tree2_4_ok, tree2_5_ok, tree2_6_ok, tree2_7_ok, tree2_8_ok, tree2_9_ok, tree2_10_ok,
      tree2_11_ok, tree2_12_ok, tree2_13_ok, tree2_14_ok, tree2_15_ok, tree2_16_ok, tree2_17_ok,
      tree2_18_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
