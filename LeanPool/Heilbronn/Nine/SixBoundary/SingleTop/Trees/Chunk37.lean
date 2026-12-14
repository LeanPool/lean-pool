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

/-! # Single-top cover, chunk 37

The cell trees of 30 base pairs (2372 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 781, words [33, 35]. -/
noncomputable def coverTree993 : Cover.Tree Split :=
  .cert (certificate4414)

theorem tree37_0_ok : checkTree (spec 33 35) [] coverTree993 = true := by
  tree_decide

/-- The cell tree of the base pair 782, words [33, 36]. -/
noncomputable def coverTree994 : Cover.Tree Split :=
  .cert (certificate4415)

theorem tree37_1_ok : checkTree (spec 33 36) [] coverTree994 = true := by
  tree_decide

/-- The cell tree of the base pair 783, words [33, 37]. -/
noncomputable def coverTree995 : Cover.Tree Split :=
  .cert (certificate4416)

theorem tree37_2_ok : checkTree (spec 33 37) [] coverTree995 = true := by
  tree_decide

/-- The cell tree of the base pair 784, words [33, 38]. -/
noncomputable def coverTree996 : Cover.Tree Split :=
  .cert (certificate4417)

theorem tree37_3_ok : checkTree (spec 33 38) [] coverTree996 = true := by
  tree_decide

/-- The cell tree of the base pair 785, words [33, 39]. -/
noncomputable def coverTree997 : Cover.Tree Split :=
  .cert (certificate4418)

theorem tree37_4_ok : checkTree (spec 33 39) [] coverTree997 = true := by
  tree_decide

/-- The cell tree of the base pair 786, words [33, 40]. -/
noncomputable def coverTree998 : Cover.Tree Split :=
  .cert (certificate4419)

theorem tree37_5_ok : checkTree (spec 33 40) [] coverTree998 = true := by
  tree_decide

/-- The cell tree of the base pair 787, words [33, 42]. -/
noncomputable def coverTree999 : Cover.Tree Split :=
  .cert (certificate4420)

theorem tree37_6_ok : checkTree (spec 33 42) [] coverTree999 = true := by
  tree_decide

/-- The cell tree of the base pair 788, words [33, 43]. -/
noncomputable def coverTree1000 : Cover.Tree Split :=
  .cert (certificate4421)

theorem tree37_7_ok : checkTree (spec 33 43) [] coverTree1000 = true := by
  tree_decide

/-- The cell tree of the base pair 789, words [33, 44]. -/
noncomputable def coverTree1001 : Cover.Tree Split :=
  .cert (certificate4422)

theorem tree37_8_ok : checkTree (spec 33 44) [] coverTree1001 = true := by
  tree_decide

/-- The cell tree of the base pair 790, words [33, 47]. -/
noncomputable def coverTree1002 : Cover.Tree Split :=
  .cert (certificate4423)

theorem tree37_9_ok : checkTree (spec 33 47) [] coverTree1002 = true := by
  tree_decide

/-- The cell tree of the base pair 791, words [33, 48]. -/
noncomputable def coverTree1003 : Cover.Tree Split :=
  .cert (certificate4424)

theorem tree37_10_ok : checkTree (spec 33 48) [] coverTree1003 = true := by
  tree_decide

/-- The cell tree of the base pair 792, words [33, 49]. -/
noncomputable def coverTree1004 : Cover.Tree Split :=
  .cert (certificate4425)

theorem tree37_11_ok : checkTree (spec 33 49) [] coverTree1004 = true := by
  tree_decide

/-- The cell tree of the base pair 793, words [34, 35]. -/
noncomputable def coverTree1005 : Cover.Tree Split :=
  .cert (certificate4426)

theorem tree37_12_ok : checkTree (spec 34 35) [] coverTree1005 = true := by
  tree_decide

/-- The cell tree of the base pair 794, words [34, 36]. -/
noncomputable def coverTree1006 : Cover.Tree Split :=
  .cert (certificate4427)

theorem tree37_13_ok : checkTree (spec 34 36) [] coverTree1006 = true := by
  tree_decide

/-- The cell tree of the base pair 795, words [34, 37]. -/
noncomputable def coverTree1007 : Cover.Tree Split :=
  .cert (certificate4428)

theorem tree37_14_ok : checkTree (spec 34 37) [] coverTree1007 = true := by
  tree_decide

/-- The cell tree of the base pair 796, words [34, 38]. -/
noncomputable def coverTree1008 : Cover.Tree Split :=
  .cert (certificate4429)

theorem tree37_15_ok : checkTree (spec 34 38) [] coverTree1008 = true := by
  tree_decide

/-- The cell tree of the base pair 797, words [34, 39]. -/
noncomputable def coverTree1009 : Cover.Tree Split :=
  .cert (certificate4430)

theorem tree37_16_ok : checkTree (spec 34 39) [] coverTree1009 = true := by
  tree_decide

/-- The cell tree of the base pair 798, words [34, 40]. -/
noncomputable def coverTree1010 : Cover.Tree Split :=
  .cert (certificate4431)

theorem tree37_17_ok : checkTree (spec 34 40) [] coverTree1010 = true := by
  tree_decide

/-- The cell tree of the base pair 799, words [34, 42]. -/
noncomputable def coverTree1011 : Cover.Tree Split :=
  .cert (certificate4432)

theorem tree37_18_ok : checkTree (spec 34 42) [] coverTree1011 = true := by
  tree_decide

/-- The cell tree of the base pair 800, words [34, 43]. -/
noncomputable def coverTree1012 : Cover.Tree Split :=
  .cert (certificate4433)

theorem tree37_19_ok : checkTree (spec 34 43) [] coverTree1012 = true := by
  tree_decide

/-- The cell tree of the base pair 801, words [34, 44]. -/
noncomputable def coverTree1013 : Cover.Tree Split :=
  .cert (certificate4434)

theorem tree37_20_ok : checkTree (spec 34 44) [] coverTree1013 = true := by
  tree_decide

/-- The cell tree of the base pair 802, words [34, 47]. -/
noncomputable def coverTree1014 : Cover.Tree Split :=
  .cert (certificate4435)

theorem tree37_21_ok : checkTree (spec 34 47) [] coverTree1014 = true := by
  tree_decide

/-- The cell tree of the base pair 803, words [34, 48]. -/
noncomputable def coverTree1015 : Cover.Tree Split :=
  .cert (certificate4436)

theorem tree37_22_ok : checkTree (spec 34 48) [] coverTree1015 = true := by
  tree_decide

/-- The cell tree of the base pair 804, words [34, 49]. -/
noncomputable def coverTree1016 : Cover.Tree Split :=
  .cert (certificate4437)

theorem tree37_23_ok : checkTree (spec 34 49) [] coverTree1016 = true := by
  tree_decide

/-- The cell tree of the base pair 805, words [35, 40]. -/
noncomputable def coverTree1017 : Cover.Tree Split :=
  .cert (certificate4438)

theorem tree37_24_ok : checkTree (spec 35 40) [] coverTree1017 = true := by
  tree_decide

/-- The cell tree of the base pair 806, words [35, 41]. -/
noncomputable def coverTree1018 : Cover.Tree Split :=
  .cert (certificate4439)

theorem tree37_25_ok : checkTree (spec 35 41) [] coverTree1018 = true := by
  tree_decide

/-- The cell tree of the base pair 807, words [35, 44]. -/
noncomputable def coverTree1019 : Cover.Tree Split :=
  .cert (certificate4440)

theorem tree37_26_ok : checkTree (spec 35 44) [] coverTree1019 = true := by
  tree_decide

/-- The cell tree of the base pair 808, words [35, 45]. -/
noncomputable def coverTree1020 : Cover.Tree Split :=
  .cert (certificate4441)

theorem tree37_27_ok : checkTree (spec 35 45) [] coverTree1020 = true := by
  tree_decide

/-- The cell tree of the base pair 809, words [35, 46]. -/
noncomputable def coverTree1021 : Cover.Tree Split :=
  .cert (certificate4442)

theorem tree37_28_ok : checkTree (spec 35 46) [] coverTree1021 = true := by
  tree_decide

/-- The cell tree of the base pair 810, words [35, 49]. -/
noncomputable def coverTree1022 : Cover.Tree Split :=
  .cert (certificate4443)

theorem tree37_29_ok : checkTree (spec 35 49) [] coverTree1022 = true := by
  tree_decide

/-- The base pairs of chunk 37 with their trees. -/
noncomputable def chunk37 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((33, 35), coverTree993),
    ((33, 36), coverTree994),
    ((33, 37), coverTree995),
    ((33, 38), coverTree996),
    ((33, 39), coverTree997),
    ((33, 40), coverTree998),
    ((33, 42), coverTree999),
    ((33, 43), coverTree1000),
    ((33, 44), coverTree1001),
    ((33, 47), coverTree1002),
    ((33, 48), coverTree1003),
    ((33, 49), coverTree1004),
    ((34, 35), coverTree1005),
    ((34, 36), coverTree1006),
    ((34, 37), coverTree1007),
    ((34, 38), coverTree1008),
    ((34, 39), coverTree1009),
    ((34, 40), coverTree1010),
    ((34, 42), coverTree1011),
    ((34, 43), coverTree1012),
    ((34, 44), coverTree1013),
    ((34, 47), coverTree1014),
    ((34, 48), coverTree1015),
    ((34, 49), coverTree1016),
    ((35, 40), coverTree1017),
    ((35, 41), coverTree1018),
    ((35, 44), coverTree1019),
    ((35, 45), coverTree1020),
    ((35, 46), coverTree1021),
    ((35, 49), coverTree1022)]

theorem chunk37_ok :
    chunk37.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk37, List.all_cons, List.all_nil, tree37_0_ok, tree37_1_ok, tree37_2_ok,
      tree37_3_ok, tree37_4_ok, tree37_5_ok, tree37_6_ok, tree37_7_ok, tree37_8_ok, tree37_9_ok,
      tree37_10_ok, tree37_11_ok, tree37_12_ok, tree37_13_ok, tree37_14_ok, tree37_15_ok,
      tree37_16_ok, tree37_17_ok, tree37_18_ok, tree37_19_ok, tree37_20_ok, tree37_21_ok,
      tree37_22_ok, tree37_23_ok, tree37_24_ok, tree37_25_ok, tree37_26_ok, tree37_27_ok,
      tree37_28_ok, tree37_29_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
