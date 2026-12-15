/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block25
public import LeanPool.Heilbronn.Nine.CertificateData.Block26

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 34

The cell trees of 24 base pairs (2425 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 685, words [26, 41]. -/
noncomputable def coverTree897 : Cover.Tree Split :=
  .cert (certificate4318)

theorem tree34_0_ok : checkTree (spec 26 41) [] coverTree897 = true := by
  tree_decide

/-- The cell tree of the base pair 686, words [26, 44]. -/
noncomputable def coverTree898 : Cover.Tree Split :=
  .cert (certificate4319)

theorem tree34_1_ok : checkTree (spec 26 44) [] coverTree898 = true := by
  tree_decide

/-- The cell tree of the base pair 687, words [26, 45]. -/
noncomputable def coverTree899 : Cover.Tree Split :=
  .cert (certificate4320)

theorem tree34_2_ok : checkTree (spec 26 45) [] coverTree899 = true := by
  tree_decide

/-- The cell tree of the base pair 688, words [26, 46]. -/
noncomputable def coverTree900 : Cover.Tree Split :=
  .cert (certificate4321)

theorem tree34_3_ok : checkTree (spec 26 46) [] coverTree900 = true := by
  tree_decide

/-- The cell tree of the base pair 689, words [26, 49]. -/
noncomputable def coverTree901 : Cover.Tree Split :=
  .cert (certificate4322)

theorem tree34_4_ok : checkTree (spec 26 49) [] coverTree901 = true := by
  tree_decide

/-- The cell tree of the base pair 690, words [26, 50]. -/
noncomputable def coverTree902 : Cover.Tree Split :=
  .cert (certificate4323)

theorem tree34_5_ok : checkTree (spec 26 50) [] coverTree902 = true := by
  tree_decide

/-- The cell tree of the base pair 691, words [26, 51]. -/
noncomputable def coverTree903 : Cover.Tree Split :=
  .cert (certificate4324)

theorem tree34_6_ok : checkTree (spec 26 51) [] coverTree903 = true := by
  tree_decide

/-- The cell tree of the base pair 692, words [27, 28]. -/
noncomputable def coverTree904 : Cover.Tree Split :=
  .cert (certificate4325)

theorem tree34_7_ok : checkTree (spec 27 28) [] coverTree904 = true := by
  tree_decide

/-- The cell tree of the base pair 693, words [27, 29]. -/
noncomputable def coverTree905 : Cover.Tree Split :=
  .cert (certificate4326)

theorem tree34_8_ok : checkTree (spec 27 29) [] coverTree905 = true := by
  tree_decide

/-- The cell tree of the base pair 694, words [27, 30]. -/
noncomputable def coverTree906 : Cover.Tree Split :=
  .cert (certificate4327)

theorem tree34_9_ok : checkTree (spec 27 30) [] coverTree906 = true := by
  tree_decide

/-- The cell tree of the base pair 695, words [27, 31]. -/
noncomputable def coverTree907 : Cover.Tree Split :=
  .cert (certificate4328)

theorem tree34_10_ok : checkTree (spec 27 31) [] coverTree907 = true := by
  tree_decide

/-- The cell tree of the base pair 696, words [27, 32]. -/
noncomputable def coverTree908 : Cover.Tree Split :=
  .cert (certificate4329)

theorem tree34_11_ok : checkTree (spec 27 32) [] coverTree908 = true := by
  tree_decide

/-- The cell tree of the base pair 697, words [27, 33]. -/
noncomputable def coverTree909 : Cover.Tree Split :=
  .cert (certificate4330)

theorem tree34_12_ok : checkTree (spec 27 33) [] coverTree909 = true := by
  tree_decide

/-- The cell tree of the base pair 698, words [27, 34]. -/
noncomputable def coverTree910 : Cover.Tree Split :=
  .cert (certificate4331)

theorem tree34_13_ok : checkTree (spec 27 34) [] coverTree910 = true := by
  tree_decide

/-- The cell tree of the base pair 699, words [27, 38]. -/
noncomputable def coverTree911 : Cover.Tree Split :=
  .cert (certificate4332)

theorem tree34_14_ok : checkTree (spec 27 38) [] coverTree911 = true := by
  tree_decide

/-- The cell tree of the base pair 700, words [27, 39]. -/
noncomputable def coverTree912 : Cover.Tree Split :=
  .cert (certificate4333)

theorem tree34_15_ok : checkTree (spec 27 39) [] coverTree912 = true := by
  tree_decide

/-- The cell tree of the base pair 701, words [27, 40]. -/
noncomputable def coverTree913 : Cover.Tree Split :=
  .cert (certificate4334)

theorem tree34_16_ok : checkTree (spec 27 40) [] coverTree913 = true := by
  tree_decide

/-- The cell tree of the base pair 702, words [27, 41]. -/
noncomputable def coverTree914 : Cover.Tree Split :=
  .cert (certificate4335)

theorem tree34_17_ok : checkTree (spec 27 41) [] coverTree914 = true := by
  tree_decide

/-- The cell tree of the base pair 703, words [27, 42]. -/
noncomputable def coverTree915 : Cover.Tree Split :=
  .cert (certificate4336)

theorem tree34_18_ok : checkTree (spec 27 42) [] coverTree915 = true := by
  tree_decide

/-- The cell tree of the base pair 704, words [27, 43]. -/
noncomputable def coverTree916 : Cover.Tree Split :=
  .cert (certificate4337)

theorem tree34_19_ok : checkTree (spec 27 43) [] coverTree916 = true := by
  tree_decide

/-- The cell tree of the base pair 705, words [27, 44]. -/
noncomputable def coverTree917 : Cover.Tree Split :=
  .cert (certificate4338)

theorem tree34_20_ok : checkTree (spec 27 44) [] coverTree917 = true := by
  tree_decide

/-- The cell tree of the base pair 706, words [27, 45]. -/
noncomputable def coverTree918 : Cover.Tree Split :=
  .cert (certificate4339)

theorem tree34_21_ok : checkTree (spec 27 45) [] coverTree918 = true := by
  tree_decide

/-- The cell tree of the base pair 707, words [27, 46]. -/
noncomputable def coverTree919 : Cover.Tree Split :=
  .cert (certificate4340)

theorem tree34_22_ok : checkTree (spec 27 46) [] coverTree919 = true := by
  tree_decide

/-- The cell tree of the base pair 708, words [27, 47]. -/
noncomputable def coverTree920 : Cover.Tree Split :=
  .cert (certificate4341)

theorem tree34_23_ok : checkTree (spec 27 47) [] coverTree920 = true := by
  tree_decide

/-- The base pairs of chunk 34 with their trees. -/
noncomputable def chunk34 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((26, 41), coverTree897),
    ((26, 44), coverTree898),
    ((26, 45), coverTree899),
    ((26, 46), coverTree900),
    ((26, 49), coverTree901),
    ((26, 50), coverTree902),
    ((26, 51), coverTree903),
    ((27, 28), coverTree904),
    ((27, 29), coverTree905),
    ((27, 30), coverTree906),
    ((27, 31), coverTree907),
    ((27, 32), coverTree908),
    ((27, 33), coverTree909),
    ((27, 34), coverTree910),
    ((27, 38), coverTree911),
    ((27, 39), coverTree912),
    ((27, 40), coverTree913),
    ((27, 41), coverTree914),
    ((27, 42), coverTree915),
    ((27, 43), coverTree916),
    ((27, 44), coverTree917),
    ((27, 45), coverTree918),
    ((27, 46), coverTree919),
    ((27, 47), coverTree920)]

theorem chunk34_ok :
    chunk34.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk34, List.all_cons, List.all_nil, tree34_0_ok, tree34_1_ok, tree34_2_ok,
      tree34_3_ok, tree34_4_ok, tree34_5_ok, tree34_6_ok, tree34_7_ok, tree34_8_ok, tree34_9_ok,
      tree34_10_ok, tree34_11_ok, tree34_12_ok, tree34_13_ok, tree34_14_ok, tree34_15_ok,
      tree34_16_ok, tree34_17_ok, tree34_18_ok, tree34_19_ok, tree34_20_ok, tree34_21_ok,
      tree34_22_ok, tree34_23_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
