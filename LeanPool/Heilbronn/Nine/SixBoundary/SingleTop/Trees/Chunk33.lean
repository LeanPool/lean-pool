/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block25

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 33

The cell trees of 17 base pairs (2479 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 668, words [25, 36]. -/
noncomputable def coverTree880 : Cover.Tree Split :=
  .cert (certificate4301)

theorem tree33_0_ok : checkTree (spec 25 36) [] coverTree880 = true := by
  tree_decide

/-- The cell tree of the base pair 669, words [25, 37]. -/
noncomputable def coverTree881 : Cover.Tree Split :=
  .cert (certificate4302)

theorem tree33_1_ok : checkTree (spec 25 37) [] coverTree881 = true := by
  tree_decide

/-- The cell tree of the base pair 670, words [25, 38]. -/
noncomputable def coverTree882 : Cover.Tree Split :=
  .cert (certificate4303)

theorem tree33_2_ok : checkTree (spec 25 38) [] coverTree882 = true := by
  tree_decide

/-- The cell tree of the base pair 671, words [25, 39]. -/
noncomputable def coverTree883 : Cover.Tree Split :=
  .cert (certificate4304)

theorem tree33_3_ok : checkTree (spec 25 39) [] coverTree883 = true := by
  tree_decide

/-- The cell tree of the base pair 672, words [25, 40]. -/
noncomputable def coverTree884 : Cover.Tree Split :=
  .cert (certificate4305)

theorem tree33_4_ok : checkTree (spec 25 40) [] coverTree884 = true := by
  tree_decide

/-- The cell tree of the base pair 673, words [25, 42]. -/
noncomputable def coverTree885 : Cover.Tree Split :=
  .cert (certificate4306)

theorem tree33_5_ok : checkTree (spec 25 42) [] coverTree885 = true := by
  tree_decide

/-- The cell tree of the base pair 674, words [25, 43]. -/
noncomputable def coverTree886 : Cover.Tree Split :=
  .cert (certificate4307)

theorem tree33_6_ok : checkTree (spec 25 43) [] coverTree886 = true := by
  tree_decide

/-- The cell tree of the base pair 675, words [25, 44]. -/
noncomputable def coverTree887 : Cover.Tree Split :=
  .cert (certificate4308)

theorem tree33_7_ok : checkTree (spec 25 44) [] coverTree887 = true := by
  tree_decide

/-- The cell tree of the base pair 676, words [25, 47]. -/
noncomputable def coverTree888 : Cover.Tree Split :=
  .cert (certificate4309)

theorem tree33_8_ok : checkTree (spec 25 47) [] coverTree888 = true := by
  tree_decide

/-- The cell tree of the base pair 677, words [25, 48]. -/
noncomputable def coverTree889 : Cover.Tree Split :=
  .cert (certificate4310)

theorem tree33_9_ok : checkTree (spec 25 48) [] coverTree889 = true := by
  tree_decide

/-- The cell tree of the base pair 678, words [25, 49]. -/
noncomputable def coverTree890 : Cover.Tree Split :=
  .cert (certificate4311)

theorem tree33_10_ok : checkTree (spec 25 49) [] coverTree890 = true := by
  tree_decide

/-- The cell tree of the base pair 679, words [26, 29]. -/
noncomputable def coverTree891 : Cover.Tree Split :=
  .cert (certificate4312)

theorem tree33_11_ok : checkTree (spec 26 29) [] coverTree891 = true := by
  tree_decide

/-- The cell tree of the base pair 680, words [26, 30]. -/
noncomputable def coverTree892 : Cover.Tree Split :=
  .cert (certificate4313)

theorem tree33_12_ok : checkTree (spec 26 30) [] coverTree892 = true := by
  tree_decide

/-- The cell tree of the base pair 681, words [26, 32]. -/
noncomputable def coverTree893 : Cover.Tree Split :=
  .cert (certificate4314)

theorem tree33_13_ok : checkTree (spec 26 32) [] coverTree893 = true := by
  tree_decide

/-- The cell tree of the base pair 682, words [26, 33]. -/
noncomputable def coverTree894 : Cover.Tree Split :=
  .cert (certificate4315)

theorem tree33_14_ok : checkTree (spec 26 33) [] coverTree894 = true := by
  tree_decide

/-- The cell tree of the base pair 683, words [26, 34]. -/
noncomputable def coverTree895 : Cover.Tree Split :=
  .cert (certificate4316)

theorem tree33_15_ok : checkTree (spec 26 34) [] coverTree895 = true := by
  tree_decide

/-- The cell tree of the base pair 684, words [26, 40]. -/
noncomputable def coverTree896 : Cover.Tree Split :=
  .cert (certificate4317)

theorem tree33_16_ok : checkTree (spec 26 40) [] coverTree896 = true := by
  tree_decide

/-- The base pairs of chunk 33 with their trees. -/
noncomputable def chunk33 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((25, 36), coverTree880),
    ((25, 37), coverTree881),
    ((25, 38), coverTree882),
    ((25, 39), coverTree883),
    ((25, 40), coverTree884),
    ((25, 42), coverTree885),
    ((25, 43), coverTree886),
    ((25, 44), coverTree887),
    ((25, 47), coverTree888),
    ((25, 48), coverTree889),
    ((25, 49), coverTree890),
    ((26, 29), coverTree891),
    ((26, 30), coverTree892),
    ((26, 32), coverTree893),
    ((26, 33), coverTree894),
    ((26, 34), coverTree895),
    ((26, 40), coverTree896)]

theorem chunk33_ok :
    chunk33.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk33, List.all_cons, List.all_nil, tree33_0_ok, tree33_1_ok, tree33_2_ok,
      tree33_3_ok, tree33_4_ok, tree33_5_ok, tree33_6_ok, tree33_7_ok, tree33_8_ok, tree33_9_ok,
      tree33_10_ok, tree33_11_ok, tree33_12_ok, tree33_13_ok, tree33_14_ok, tree33_15_ok,
      tree33_16_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
