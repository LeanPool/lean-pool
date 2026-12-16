/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block26

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 35

The cell trees of 32 base pairs (2360 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 709, words [27, 48]. -/
noncomputable def coverTree921 : Cover.Tree Split :=
  .cert (certificate4342)

theorem tree35_0_ok : checkTree (spec 27 48) [] coverTree921 = true := by
  tree_decide

/-- The cell tree of the base pair 710, words [27, 49]. -/
noncomputable def coverTree922 : Cover.Tree Split :=
  .cert (certificate4343)

theorem tree35_1_ok : checkTree (spec 27 49) [] coverTree922 = true := by
  tree_decide

/-- The cell tree of the base pair 711, words [27, 50]. -/
noncomputable def coverTree923 : Cover.Tree Split :=
  .cert (certificate4344)

theorem tree35_2_ok : checkTree (spec 27 50) [] coverTree923 = true := by
  tree_decide

/-- The cell tree of the base pair 712, words [27, 51]. -/
noncomputable def coverTree924 : Cover.Tree Split :=
  .cert (certificate4345)

theorem tree35_3_ok : checkTree (spec 27 51) [] coverTree924 = true := by
  tree_decide

/-- The cell tree of the base pair 713, words [28, 29]. -/
noncomputable def coverTree925 : Cover.Tree Split :=
  .cert (certificate4346)

theorem tree35_4_ok : checkTree (spec 28 29) [] coverTree925 = true := by
  tree_decide

/-- The cell tree of the base pair 714, words [28, 30]. -/
noncomputable def coverTree926 : Cover.Tree Split :=
  .cert (certificate4347)

theorem tree35_5_ok : checkTree (spec 28 30) [] coverTree926 = true := by
  tree_decide

/-- The cell tree of the base pair 715, words [28, 33]. -/
noncomputable def coverTree927 : Cover.Tree Split :=
  .cert (certificate4348)

theorem tree35_6_ok : checkTree (spec 28 33) [] coverTree927 = true := by
  tree_decide

/-- The cell tree of the base pair 716, words [28, 34]. -/
noncomputable def coverTree928 : Cover.Tree Split :=
  .cert (certificate4349)

theorem tree35_7_ok : checkTree (spec 28 34) [] coverTree928 = true := by
  tree_decide

/-- The cell tree of the base pair 717, words [28, 37]. -/
noncomputable def coverTree929 : Cover.Tree Split :=
  .cert (certificate4350)

theorem tree35_8_ok : checkTree (spec 28 37) [] coverTree929 = true := by
  tree_decide

/-- The cell tree of the base pair 718, words [28, 40]. -/
noncomputable def coverTree930 : Cover.Tree Split :=
  .cert (certificate4351)

theorem tree35_9_ok : checkTree (spec 28 40) [] coverTree930 = true := by
  tree_decide

/-- The cell tree of the base pair 719, words [28, 41]. -/
noncomputable def coverTree931 : Cover.Tree Split :=
  .cert (certificate4352)

theorem tree35_10_ok : checkTree (spec 28 41) [] coverTree931 = true := by
  tree_decide

/-- The cell tree of the base pair 720, words [28, 45]. -/
noncomputable def coverTree932 : Cover.Tree Split :=
  .cert (certificate4353)

theorem tree35_11_ok : checkTree (spec 28 45) [] coverTree932 = true := by
  tree_decide

/-- The cell tree of the base pair 721, words [28, 46]. -/
noncomputable def coverTree933 : Cover.Tree Split :=
  .cert (certificate4354)

theorem tree35_12_ok : checkTree (spec 28 46) [] coverTree933 = true := by
  tree_decide

/-- The cell tree of the base pair 722, words [28, 50]. -/
noncomputable def coverTree934 : Cover.Tree Split :=
  .cert (certificate4355)

theorem tree35_13_ok : checkTree (spec 28 50) [] coverTree934 = true := by
  tree_decide

/-- The cell tree of the base pair 723, words [28, 51]. -/
noncomputable def coverTree935 : Cover.Tree Split :=
  .cert (certificate4356)

theorem tree35_14_ok : checkTree (spec 28 51) [] coverTree935 = true := by
  tree_decide

/-- The cell tree of the base pair 724, words [29, 30]. -/
noncomputable def coverTree936 : Cover.Tree Split :=
  .cert (certificate4357)

theorem tree35_15_ok : checkTree (spec 29 30) [] coverTree936 = true := by
  tree_decide

/-- The cell tree of the base pair 725, words [29, 31]. -/
noncomputable def coverTree937 : Cover.Tree Split :=
  .cert (certificate4358)

theorem tree35_16_ok : checkTree (spec 29 31) [] coverTree937 = true := by
  tree_decide

/-- The cell tree of the base pair 726, words [29, 33]. -/
noncomputable def coverTree938 : Cover.Tree Split :=
  .cert (certificate4359)

theorem tree35_17_ok : checkTree (spec 29 33) [] coverTree938 = true := by
  tree_decide

/-- The cell tree of the base pair 727, words [29, 34]. -/
noncomputable def coverTree939 : Cover.Tree Split :=
  .cert (certificate4360)

theorem tree35_18_ok : checkTree (spec 29 34) [] coverTree939 = true := by
  tree_decide

/-- The cell tree of the base pair 728, words [29, 35]. -/
noncomputable def coverTree940 : Cover.Tree Split :=
  .cert (certificate4361)

theorem tree35_19_ok : checkTree (spec 29 35) [] coverTree940 = true := by
  tree_decide

/-- The cell tree of the base pair 729, words [29, 36]. -/
noncomputable def coverTree941 : Cover.Tree Split :=
  .cert (certificate4362)

theorem tree35_20_ok : checkTree (spec 29 36) [] coverTree941 = true := by
  tree_decide

/-- The cell tree of the base pair 730, words [29, 37]. -/
noncomputable def coverTree942 : Cover.Tree Split :=
  .cert (certificate4363)

theorem tree35_21_ok : checkTree (spec 29 37) [] coverTree942 = true := by
  tree_decide

/-- The cell tree of the base pair 731, words [29, 38]. -/
noncomputable def coverTree943 : Cover.Tree Split :=
  .cert (certificate4364)

theorem tree35_22_ok : checkTree (spec 29 38) [] coverTree943 = true := by
  tree_decide

/-- The cell tree of the base pair 732, words [29, 39]. -/
noncomputable def coverTree944 : Cover.Tree Split :=
  .cert (certificate4365)

theorem tree35_23_ok : checkTree (spec 29 39) [] coverTree944 = true := by
  tree_decide

/-- The cell tree of the base pair 733, words [29, 41]. -/
noncomputable def coverTree945 : Cover.Tree Split :=
  .cert (certificate4366)

theorem tree35_24_ok : checkTree (spec 29 41) [] coverTree945 = true := by
  tree_decide

/-- The cell tree of the base pair 734, words [29, 42]. -/
noncomputable def coverTree946 : Cover.Tree Split :=
  .cert (certificate4367)

theorem tree35_25_ok : checkTree (spec 29 42) [] coverTree946 = true := by
  tree_decide

/-- The cell tree of the base pair 735, words [29, 43]. -/
noncomputable def coverTree947 : Cover.Tree Split :=
  .cert (certificate4368)

theorem tree35_26_ok : checkTree (spec 29 43) [] coverTree947 = true := by
  tree_decide

/-- The cell tree of the base pair 736, words [29, 45]. -/
noncomputable def coverTree948 : Cover.Tree Split :=
  .cert (certificate4369)

theorem tree35_27_ok : checkTree (spec 29 45) [] coverTree948 = true := by
  tree_decide

/-- The cell tree of the base pair 737, words [29, 46]. -/
noncomputable def coverTree949 : Cover.Tree Split :=
  .cert (certificate4370)

theorem tree35_28_ok : checkTree (spec 29 46) [] coverTree949 = true := by
  tree_decide

/-- The cell tree of the base pair 738, words [29, 47]. -/
noncomputable def coverTree950 : Cover.Tree Split :=
  .cert (certificate4371)

theorem tree35_29_ok : checkTree (spec 29 47) [] coverTree950 = true := by
  tree_decide

/-- The cell tree of the base pair 739, words [29, 48]. -/
noncomputable def coverTree951 : Cover.Tree Split :=
  .cert (certificate4372)

theorem tree35_30_ok : checkTree (spec 29 48) [] coverTree951 = true := by
  tree_decide

/-- The cell tree of the base pair 740, words [29, 50]. -/
noncomputable def coverTree952 : Cover.Tree Split :=
  .cert (certificate4373)

theorem tree35_31_ok : checkTree (spec 29 50) [] coverTree952 = true := by
  tree_decide

/-- The base pairs of chunk 35 with their trees. -/
noncomputable def chunk35 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((27, 48), coverTree921),
    ((27, 49), coverTree922),
    ((27, 50), coverTree923),
    ((27, 51), coverTree924),
    ((28, 29), coverTree925),
    ((28, 30), coverTree926),
    ((28, 33), coverTree927),
    ((28, 34), coverTree928),
    ((28, 37), coverTree929),
    ((28, 40), coverTree930),
    ((28, 41), coverTree931),
    ((28, 45), coverTree932),
    ((28, 46), coverTree933),
    ((28, 50), coverTree934),
    ((28, 51), coverTree935),
    ((29, 30), coverTree936),
    ((29, 31), coverTree937),
    ((29, 33), coverTree938),
    ((29, 34), coverTree939),
    ((29, 35), coverTree940),
    ((29, 36), coverTree941),
    ((29, 37), coverTree942),
    ((29, 38), coverTree943),
    ((29, 39), coverTree944),
    ((29, 41), coverTree945),
    ((29, 42), coverTree946),
    ((29, 43), coverTree947),
    ((29, 45), coverTree948),
    ((29, 46), coverTree949),
    ((29, 47), coverTree950),
    ((29, 48), coverTree951),
    ((29, 50), coverTree952)]

theorem chunk35_ok :
    chunk35.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk35, List.all_cons, List.all_nil, tree35_0_ok, tree35_1_ok, tree35_2_ok,
      tree35_3_ok, tree35_4_ok, tree35_5_ok, tree35_6_ok, tree35_7_ok, tree35_8_ok, tree35_9_ok,
      tree35_10_ok, tree35_11_ok, tree35_12_ok, tree35_13_ok, tree35_14_ok, tree35_15_ok,
      tree35_16_ok, tree35_17_ok, tree35_18_ok, tree35_19_ok, tree35_20_ok, tree35_21_ok,
      tree35_22_ok, tree35_23_ok, tree35_24_ok, tree35_25_ok, tree35_26_ok, tree35_27_ok,
      tree35_28_ok, tree35_29_ok, tree35_30_ok, tree35_31_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
