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

/-! # Single-top cover, chunk 32

The cell trees of 28 base pairs (2456 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 640, words [24, 26]. -/
noncomputable def coverTree852 : Cover.Tree Split :=
  .cert (certificate4273)

theorem tree32_0_ok : checkTree (spec 24 26) [] coverTree852 = true := by
  tree_decide

/-- The cell tree of the base pair 641, words [24, 27]. -/
noncomputable def coverTree853 : Cover.Tree Split :=
  .cert (certificate4274)

theorem tree32_1_ok : checkTree (spec 24 27) [] coverTree853 = true := by
  tree_decide

/-- The cell tree of the base pair 642, words [24, 28]. -/
noncomputable def coverTree854 : Cover.Tree Split :=
  .cert (certificate4275)

theorem tree32_2_ok : checkTree (spec 24 28) [] coverTree854 = true := by
  tree_decide

/-- The cell tree of the base pair 643, words [24, 30]. -/
noncomputable def coverTree855 : Cover.Tree Split :=
  .cert (certificate4276)

theorem tree32_3_ok : checkTree (spec 24 30) [] coverTree855 = true := by
  tree_decide

/-- The cell tree of the base pair 644, words [24, 31]. -/
noncomputable def coverTree856 : Cover.Tree Split :=
  .cert (certificate4277)

theorem tree32_4_ok : checkTree (spec 24 31) [] coverTree856 = true := by
  tree_decide

/-- The cell tree of the base pair 645, words [24, 33]. -/
noncomputable def coverTree857 : Cover.Tree Split :=
  .cert (certificate4278)

theorem tree32_5_ok : checkTree (spec 24 33) [] coverTree857 = true := by
  tree_decide

/-- The cell tree of the base pair 646, words [24, 34]. -/
noncomputable def coverTree858 : Cover.Tree Split :=
  .cert (certificate4279)

theorem tree32_6_ok : checkTree (spec 24 34) [] coverTree858 = true := by
  tree_decide

/-- The cell tree of the base pair 647, words [24, 35]. -/
noncomputable def coverTree859 : Cover.Tree Split :=
  .cert (certificate4280)

theorem tree32_7_ok : checkTree (spec 24 35) [] coverTree859 = true := by
  tree_decide

/-- The cell tree of the base pair 648, words [24, 36]. -/
noncomputable def coverTree860 : Cover.Tree Split :=
  .cert (certificate4281)

theorem tree32_8_ok : checkTree (spec 24 36) [] coverTree860 = true := by
  tree_decide

/-- The cell tree of the base pair 649, words [24, 37]. -/
noncomputable def coverTree861 : Cover.Tree Split :=
  .cert (certificate4282)

theorem tree32_9_ok : checkTree (spec 24 37) [] coverTree861 = true := by
  tree_decide

/-- The cell tree of the base pair 650, words [24, 38]. -/
noncomputable def coverTree862 : Cover.Tree Split :=
  .cert (certificate4283)

theorem tree32_10_ok : checkTree (spec 24 38) [] coverTree862 = true := by
  tree_decide

/-- The cell tree of the base pair 651, words [24, 39]. -/
noncomputable def coverTree863 : Cover.Tree Split :=
  .cert (certificate4284)

theorem tree32_11_ok : checkTree (spec 24 39) [] coverTree863 = true := by
  tree_decide

/-- The cell tree of the base pair 652, words [24, 41]. -/
noncomputable def coverTree864 : Cover.Tree Split :=
  .cert (certificate4285)

theorem tree32_12_ok : checkTree (spec 24 41) [] coverTree864 = true := by
  tree_decide

/-- The cell tree of the base pair 653, words [24, 42]. -/
noncomputable def coverTree865 : Cover.Tree Split :=
  .cert (certificate4286)

theorem tree32_13_ok : checkTree (spec 24 42) [] coverTree865 = true := by
  tree_decide

/-- The cell tree of the base pair 654, words [24, 43]. -/
noncomputable def coverTree866 : Cover.Tree Split :=
  .cert (certificate4287)

theorem tree32_14_ok : checkTree (spec 24 43) [] coverTree866 = true := by
  tree_decide

/-- The cell tree of the base pair 655, words [24, 45]. -/
noncomputable def coverTree867 : Cover.Tree Split :=
  .cert (certificate4288)

theorem tree32_15_ok : checkTree (spec 24 45) [] coverTree867 = true := by
  tree_decide

/-- The cell tree of the base pair 656, words [24, 46]. -/
noncomputable def coverTree868 : Cover.Tree Split :=
  .cert (certificate4289)

theorem tree32_16_ok : checkTree (spec 24 46) [] coverTree868 = true := by
  tree_decide

/-- The cell tree of the base pair 657, words [24, 47]. -/
noncomputable def coverTree869 : Cover.Tree Split :=
  .cert (certificate4290)

theorem tree32_17_ok : checkTree (spec 24 47) [] coverTree869 = true := by
  tree_decide

/-- The cell tree of the base pair 658, words [24, 48]. -/
noncomputable def coverTree870 : Cover.Tree Split :=
  .cert (certificate4291)

theorem tree32_18_ok : checkTree (spec 24 48) [] coverTree870 = true := by
  tree_decide

/-- The cell tree of the base pair 659, words [24, 50]. -/
noncomputable def coverTree871 : Cover.Tree Split :=
  .cert (certificate4292)

theorem tree32_19_ok : checkTree (spec 24 50) [] coverTree871 = true := by
  tree_decide

/-- The cell tree of the base pair 660, words [24, 51]. -/
noncomputable def coverTree872 : Cover.Tree Split :=
  .cert (certificate4293)

theorem tree32_20_ok : checkTree (spec 24 51) [] coverTree872 = true := by
  tree_decide

/-- The cell tree of the base pair 661, words [25, 26]. -/
noncomputable def coverTree873 : Cover.Tree Split :=
  .cert (certificate4294)

theorem tree32_21_ok : checkTree (spec 25 26) [] coverTree873 = true := by
  tree_decide

/-- The cell tree of the base pair 662, words [25, 27]. -/
noncomputable def coverTree874 : Cover.Tree Split :=
  .cert (certificate4295)

theorem tree32_22_ok : checkTree (spec 25 27) [] coverTree874 = true := by
  tree_decide

/-- The cell tree of the base pair 663, words [25, 28]. -/
noncomputable def coverTree875 : Cover.Tree Split :=
  .cert (certificate4296)

theorem tree32_23_ok : checkTree (spec 25 28) [] coverTree875 = true := by
  tree_decide

/-- The cell tree of the base pair 664, words [25, 29]. -/
noncomputable def coverTree876 : Cover.Tree Split :=
  .cert (certificate4297)

theorem tree32_24_ok : checkTree (spec 25 29) [] coverTree876 = true := by
  tree_decide

/-- The cell tree of the base pair 665, words [25, 31]. -/
noncomputable def coverTree877 : Cover.Tree Split :=
  .cert (certificate4298)

theorem tree32_25_ok : checkTree (spec 25 31) [] coverTree877 = true := by
  tree_decide

/-- The cell tree of the base pair 666, words [25, 32]. -/
noncomputable def coverTree878 : Cover.Tree Split :=
  .cert (certificate4299)

theorem tree32_26_ok : checkTree (spec 25 32) [] coverTree878 = true := by
  tree_decide

/-- The cell tree of the base pair 667, words [25, 35]. -/
noncomputable def coverTree879 : Cover.Tree Split :=
  .cert (certificate4300)

theorem tree32_27_ok : checkTree (spec 25 35) [] coverTree879 = true := by
  tree_decide

/-- The base pairs of chunk 32 with their trees. -/
noncomputable def chunk32 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((24, 26), coverTree852),
    ((24, 27), coverTree853),
    ((24, 28), coverTree854),
    ((24, 30), coverTree855),
    ((24, 31), coverTree856),
    ((24, 33), coverTree857),
    ((24, 34), coverTree858),
    ((24, 35), coverTree859),
    ((24, 36), coverTree860),
    ((24, 37), coverTree861),
    ((24, 38), coverTree862),
    ((24, 39), coverTree863),
    ((24, 41), coverTree864),
    ((24, 42), coverTree865),
    ((24, 43), coverTree866),
    ((24, 45), coverTree867),
    ((24, 46), coverTree868),
    ((24, 47), coverTree869),
    ((24, 48), coverTree870),
    ((24, 50), coverTree871),
    ((24, 51), coverTree872),
    ((25, 26), coverTree873),
    ((25, 27), coverTree874),
    ((25, 28), coverTree875),
    ((25, 29), coverTree876),
    ((25, 31), coverTree877),
    ((25, 32), coverTree878),
    ((25, 35), coverTree879)]

theorem chunk32_ok :
    chunk32.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk32, List.all_cons, List.all_nil, tree32_0_ok, tree32_1_ok, tree32_2_ok,
      tree32_3_ok, tree32_4_ok, tree32_5_ok, tree32_6_ok, tree32_7_ok, tree32_8_ok, tree32_9_ok,
      tree32_10_ok, tree32_11_ok, tree32_12_ok, tree32_13_ok, tree32_14_ok, tree32_15_ok,
      tree32_16_ok, tree32_17_ok, tree32_18_ok, tree32_19_ok, tree32_20_ok, tree32_21_ok,
      tree32_22_ok, tree32_23_ok, tree32_24_ok, tree32_25_ok, tree32_26_ok, tree32_27_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
