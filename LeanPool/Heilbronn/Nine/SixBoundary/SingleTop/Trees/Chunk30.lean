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

/-! # Single-top cover, chunk 30

The cell trees of 23 base pairs (2452 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 597, words [21, 46]. -/
noncomputable def coverTree809 : Cover.Tree Split :=
  .cert (certificate4230)

theorem tree30_0_ok : checkTree (spec 21 46) [] coverTree809 = true := by
  tree_decide

/-- The cell tree of the base pair 598, words [21, 49]. -/
noncomputable def coverTree810 : Cover.Tree Split :=
  .cert (certificate4231)

theorem tree30_1_ok : checkTree (spec 21 49) [] coverTree810 = true := by
  tree_decide

/-- The cell tree of the base pair 599, words [21, 50]. -/
noncomputable def coverTree811 : Cover.Tree Split :=
  .cert (certificate4232)

theorem tree30_2_ok : checkTree (spec 21 50) [] coverTree811 = true := by
  tree_decide

/-- The cell tree of the base pair 600, words [21, 51]. -/
noncomputable def coverTree812 : Cover.Tree Split :=
  .cert (certificate4233)

theorem tree30_3_ok : checkTree (spec 21 51) [] coverTree812 = true := by
  tree_decide

/-- The cell tree of the base pair 601, words [22, 23]. -/
noncomputable def coverTree813 : Cover.Tree Split :=
  .cert (certificate4234)

theorem tree30_4_ok : checkTree (spec 22 23) [] coverTree813 = true := by
  tree_decide

/-- The cell tree of the base pair 602, words [22, 24]. -/
noncomputable def coverTree814 : Cover.Tree Split :=
  .cert (certificate4235)

theorem tree30_5_ok : checkTree (spec 22 24) [] coverTree814 = true := by
  tree_decide

/-- The cell tree of the base pair 603, words [22, 25]. -/
noncomputable def coverTree815 : Cover.Tree Split :=
  .cert (certificate4236)

theorem tree30_6_ok : checkTree (spec 22 25) [] coverTree815 = true := by
  tree_decide

/-- The cell tree of the base pair 604, words [22, 28]. -/
noncomputable def coverTree816 : Cover.Tree Split :=
  .cert (certificate4237)

theorem tree30_7_ok : checkTree (spec 22 28) [] coverTree816 = true := by
  tree_decide

/-- The cell tree of the base pair 605, words [22, 29]. -/
noncomputable def coverTree817 : Cover.Tree Split :=
  .cert (certificate4238)

theorem tree30_8_ok : checkTree (spec 22 29) [] coverTree817 = true := by
  tree_decide

/-- The cell tree of the base pair 606, words [22, 30]. -/
noncomputable def coverTree818 : Cover.Tree Split :=
  .cert (certificate4239)

theorem tree30_9_ok : checkTree (spec 22 30) [] coverTree818 = true := by
  tree_decide

/-- The cell tree of the base pair 607, words [22, 31]. -/
noncomputable def coverTree819 : Cover.Tree Split :=
  .cert (certificate4240)

theorem tree30_10_ok : checkTree (spec 22 31) [] coverTree819 = true := by
  tree_decide

/-- The cell tree of the base pair 608, words [22, 32]. -/
noncomputable def coverTree820 : Cover.Tree Split :=
  .cert (certificate4241)

theorem tree30_11_ok : checkTree (spec 22 32) [] coverTree820 = true := by
  tree_decide

/-- The cell tree of the base pair 609, words [22, 33]. -/
noncomputable def coverTree821 : Cover.Tree Split :=
  .cert (certificate4242)

theorem tree30_12_ok : checkTree (spec 22 33) [] coverTree821 = true := by
  tree_decide

/-- The cell tree of the base pair 610, words [22, 34]. -/
noncomputable def coverTree822 : Cover.Tree Split :=
  .cert (certificate4243)

theorem tree30_13_ok : checkTree (spec 22 34) [] coverTree822 = true := by
  tree_decide

/-- The cell tree of the base pair 611, words [22, 38]. -/
noncomputable def coverTree823 : Cover.Tree Split :=
  .cert (certificate4244)

theorem tree30_14_ok : checkTree (spec 22 38) [] coverTree823 = true := by
  tree_decide

/-- The cell tree of the base pair 612, words [22, 39]. -/
noncomputable def coverTree824 : Cover.Tree Split :=
  .cert (certificate4245)

theorem tree30_15_ok : checkTree (spec 22 39) [] coverTree824 = true := by
  tree_decide

/-- The cell tree of the base pair 613, words [22, 40]. -/
noncomputable def coverTree825 : Cover.Tree Split :=
  .cert (certificate4246)

theorem tree30_16_ok : checkTree (spec 22 40) [] coverTree825 = true := by
  tree_decide

/-- The cell tree of the base pair 614, words [22, 41]. -/
noncomputable def coverTree826 : Cover.Tree Split :=
  .cert (certificate4247)

theorem tree30_17_ok : checkTree (spec 22 41) [] coverTree826 = true := by
  tree_decide

/-- The cell tree of the base pair 615, words [22, 42]. -/
noncomputable def coverTree827 : Cover.Tree Split :=
  .cert (certificate4248)

theorem tree30_18_ok : checkTree (spec 22 42) [] coverTree827 = true := by
  tree_decide

/-- The cell tree of the base pair 616, words [22, 43]. -/
noncomputable def coverTree828 : Cover.Tree Split :=
  .cert (certificate4249)

theorem tree30_19_ok : checkTree (spec 22 43) [] coverTree828 = true := by
  tree_decide

/-- The cell tree of the base pair 617, words [22, 44]. -/
noncomputable def coverTree829 : Cover.Tree Split :=
  .cert (certificate4250)

theorem tree30_20_ok : checkTree (spec 22 44) [] coverTree829 = true := by
  tree_decide

/-- The cell tree of the base pair 618, words [22, 45]. -/
noncomputable def coverTree830 : Cover.Tree Split :=
  .cert (certificate4251)

theorem tree30_21_ok : checkTree (spec 22 45) [] coverTree830 = true := by
  tree_decide

/-- The cell tree of the base pair 619, words [22, 46]. -/
noncomputable def coverTree831 : Cover.Tree Split :=
  .cert (certificate4252)

theorem tree30_22_ok : checkTree (spec 22 46) [] coverTree831 = true := by
  tree_decide

/-- The base pairs of chunk 30 with their trees. -/
noncomputable def chunk30 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((21, 46), coverTree809),
    ((21, 49), coverTree810),
    ((21, 50), coverTree811),
    ((21, 51), coverTree812),
    ((22, 23), coverTree813),
    ((22, 24), coverTree814),
    ((22, 25), coverTree815),
    ((22, 28), coverTree816),
    ((22, 29), coverTree817),
    ((22, 30), coverTree818),
    ((22, 31), coverTree819),
    ((22, 32), coverTree820),
    ((22, 33), coverTree821),
    ((22, 34), coverTree822),
    ((22, 38), coverTree823),
    ((22, 39), coverTree824),
    ((22, 40), coverTree825),
    ((22, 41), coverTree826),
    ((22, 42), coverTree827),
    ((22, 43), coverTree828),
    ((22, 44), coverTree829),
    ((22, 45), coverTree830),
    ((22, 46), coverTree831)]

theorem chunk30_ok :
    chunk30.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk30, List.all_cons, List.all_nil, tree30_0_ok, tree30_1_ok, tree30_2_ok,
      tree30_3_ok, tree30_4_ok, tree30_5_ok, tree30_6_ok, tree30_7_ok, tree30_8_ok, tree30_9_ok,
      tree30_10_ok, tree30_11_ok, tree30_12_ok, tree30_13_ok, tree30_14_ok, tree30_15_ok,
      tree30_16_ok, tree30_17_ok, tree30_18_ok, tree30_19_ok, tree30_20_ok, tree30_21_ok,
      tree30_22_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
