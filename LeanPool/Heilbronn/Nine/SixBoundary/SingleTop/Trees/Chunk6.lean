/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block21

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 6

The cell trees of 27 base pairs (2480 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 106, words [3, 20]. -/
noncomputable def coverTree217 : Cover.Tree Split :=
  .cert (certificate3730)

theorem tree6_0_ok : checkTree (spec 3 20) [] coverTree217 = true := by
  tree_decide

/-- The cell tree of the base pair 107, words [3, 21]. -/
noncomputable def coverTree218 : Cover.Tree Split :=
  .cert (certificate3731)

theorem tree6_1_ok : checkTree (spec 3 21) [] coverTree218 = true := by
  tree_decide

/-- The cell tree of the base pair 108, words [3, 22]. -/
noncomputable def coverTree219 : Cover.Tree Split :=
  .cert (certificate3732)

theorem tree6_2_ok : checkTree (spec 3 22) [] coverTree219 = true := by
  tree_decide

/-- The cell tree of the base pair 109, words [3, 23]. -/
noncomputable def coverTree220 : Cover.Tree Split :=
  .cert (certificate3733)

theorem tree6_3_ok : checkTree (spec 3 23) [] coverTree220 = true := by
  tree_decide

/-- The cell tree of the base pair 110, words [3, 24]. -/
noncomputable def coverTree221 : Cover.Tree Split :=
  .cert (certificate3734)

theorem tree6_4_ok : checkTree (spec 3 24) [] coverTree221 = true := by
  tree_decide

/-- The cell tree of the base pair 111, words [3, 26]. -/
noncomputable def coverTree222 : Cover.Tree Split :=
  .cert (certificate3735)

theorem tree6_5_ok : checkTree (spec 3 26) [] coverTree222 = true := by
  tree_decide

/-- The cell tree of the base pair 112, words [3, 27]. -/
noncomputable def coverTree223 : Cover.Tree Split :=
  .cert (certificate3736)

theorem tree6_6_ok : checkTree (spec 3 27) [] coverTree223 = true := by
  tree_decide

/-- The cell tree of the base pair 113, words [3, 28]. -/
noncomputable def coverTree224 : Cover.Tree Split :=
  .cert (certificate3737)

theorem tree6_7_ok : checkTree (spec 3 28) [] coverTree224 = true := by
  tree_decide

/-- The cell tree of the base pair 114, words [3, 29]. -/
noncomputable def coverTree225 : Cover.Tree Split :=
  .cert (certificate3738)

theorem tree6_8_ok : checkTree (spec 3 29) [] coverTree225 = true := by
  tree_decide

/-- The cell tree of the base pair 115, words [3, 31]. -/
noncomputable def coverTree226 : Cover.Tree Split :=
  .cert (certificate3739)

theorem tree6_9_ok : checkTree (spec 3 31) [] coverTree226 = true := by
  tree_decide

/-- The cell tree of the base pair 116, words [3, 32]. -/
noncomputable def coverTree227 : Cover.Tree Split :=
  .cert (certificate3740)

theorem tree6_10_ok : checkTree (spec 3 32) [] coverTree227 = true := by
  tree_decide

/-- The cell tree of the base pair 117, words [3, 35]. -/
noncomputable def coverTree228 : Cover.Tree Split :=
  .cert (certificate3741)

theorem tree6_11_ok : checkTree (spec 3 35) [] coverTree228 = true := by
  tree_decide

/-- The cell tree of the base pair 118, words [3, 36]. -/
noncomputable def coverTree229 : Cover.Tree Split :=
  .cert (certificate3742)

theorem tree6_12_ok : checkTree (spec 3 36) [] coverTree229 = true := by
  tree_decide

/-- The cell tree of the base pair 119, words [3, 37]. -/
noncomputable def coverTree230 : Cover.Tree Split :=
  .cert (certificate3743)

theorem tree6_13_ok : checkTree (spec 3 37) [] coverTree230 = true := by
  tree_decide

/-- The cell tree of the base pair 120, words [3, 38]. -/
noncomputable def coverTree231 : Cover.Tree Split :=
  .cert (certificate3744)

theorem tree6_14_ok : checkTree (spec 3 38) [] coverTree231 = true := by
  tree_decide

/-- The cell tree of the base pair 121, words [3, 39]. -/
noncomputable def coverTree232 : Cover.Tree Split :=
  .cert (certificate3745)

theorem tree6_15_ok : checkTree (spec 3 39) [] coverTree232 = true := by
  tree_decide

/-- The cell tree of the base pair 122, words [3, 40]. -/
noncomputable def coverTree233 : Cover.Tree Split :=
  .cert (certificate3746)

theorem tree6_16_ok : checkTree (spec 3 40) [] coverTree233 = true := by
  tree_decide

/-- The cell tree of the base pair 123, words [3, 42]. -/
noncomputable def coverTree234 : Cover.Tree Split :=
  .cert (certificate3747)

theorem tree6_17_ok : checkTree (spec 3 42) [] coverTree234 = true := by
  tree_decide

/-- The cell tree of the base pair 124, words [3, 43]. -/
noncomputable def coverTree235 : Cover.Tree Split :=
  .cert (certificate3748)

theorem tree6_18_ok : checkTree (spec 3 43) [] coverTree235 = true := by
  tree_decide

/-- The cell tree of the base pair 125, words [3, 44]. -/
noncomputable def coverTree236 : Cover.Tree Split :=
  .cert (certificate3749)

theorem tree6_19_ok : checkTree (spec 3 44) [] coverTree236 = true := by
  tree_decide

/-- The cell tree of the base pair 126, words [3, 47]. -/
noncomputable def coverTree237 : Cover.Tree Split :=
  .cert (certificate3750)

theorem tree6_20_ok : checkTree (spec 3 47) [] coverTree237 = true := by
  tree_decide

/-- The cell tree of the base pair 127, words [3, 48]. -/
noncomputable def coverTree238 : Cover.Tree Split :=
  .cert (certificate3751)

theorem tree6_21_ok : checkTree (spec 3 48) [] coverTree238 = true := by
  tree_decide

/-- The cell tree of the base pair 128, words [3, 49]. -/
noncomputable def coverTree239 : Cover.Tree Split :=
  .cert (certificate3752)

theorem tree6_22_ok : checkTree (spec 3 49) [] coverTree239 = true := by
  tree_decide

/-- The cell tree of the base pair 129, words [4, 5]. -/
noncomputable def coverTree240 : Cover.Tree Split :=
  .cert (certificate3753)

theorem tree6_23_ok : checkTree (spec 4 5) [] coverTree240 = true := by
  tree_decide

/-- The cell tree of the base pair 130, words [4, 6]. -/
noncomputable def coverTree241 : Cover.Tree Split :=
  .cert (certificate3754)

theorem tree6_24_ok : checkTree (spec 4 6) [] coverTree241 = true := by
  tree_decide

/-- The cell tree of the base pair 131, words [4, 7]. -/
noncomputable def coverTree242 : Cover.Tree Split :=
  .cert (certificate3755)

theorem tree6_25_ok : checkTree (spec 4 7) [] coverTree242 = true := by
  tree_decide

/-- The cell tree of the base pair 132, words [4, 9]. -/
noncomputable def coverTree243 : Cover.Tree Split :=
  .cert (certificate3756)

theorem tree6_26_ok : checkTree (spec 4 9) [] coverTree243 = true := by
  tree_decide

/-- The base pairs of chunk 6 with their trees. -/
noncomputable def chunk6 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((3, 20), coverTree217),
    ((3, 21), coverTree218),
    ((3, 22), coverTree219),
    ((3, 23), coverTree220),
    ((3, 24), coverTree221),
    ((3, 26), coverTree222),
    ((3, 27), coverTree223),
    ((3, 28), coverTree224),
    ((3, 29), coverTree225),
    ((3, 31), coverTree226),
    ((3, 32), coverTree227),
    ((3, 35), coverTree228),
    ((3, 36), coverTree229),
    ((3, 37), coverTree230),
    ((3, 38), coverTree231),
    ((3, 39), coverTree232),
    ((3, 40), coverTree233),
    ((3, 42), coverTree234),
    ((3, 43), coverTree235),
    ((3, 44), coverTree236),
    ((3, 47), coverTree237),
    ((3, 48), coverTree238),
    ((3, 49), coverTree239),
    ((4, 5), coverTree240),
    ((4, 6), coverTree241),
    ((4, 7), coverTree242),
    ((4, 9), coverTree243)]

theorem chunk6_ok :
    chunk6.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk6, List.all_cons, List.all_nil, tree6_0_ok, tree6_1_ok, tree6_2_ok, tree6_3_ok,
      tree6_4_ok, tree6_5_ok, tree6_6_ok, tree6_7_ok, tree6_8_ok, tree6_9_ok, tree6_10_ok,
      tree6_11_ok, tree6_12_ok, tree6_13_ok, tree6_14_ok, tree6_15_ok, tree6_16_ok, tree6_17_ok,
      tree6_18_ok, tree6_19_ok, tree6_20_ok, tree6_21_ok, tree6_22_ok, tree6_23_ok, tree6_24_ok,
      tree6_25_ok, tree6_26_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
