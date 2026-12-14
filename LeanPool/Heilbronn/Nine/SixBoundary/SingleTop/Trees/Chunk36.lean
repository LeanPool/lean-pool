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

/-! # Single-top cover, chunk 36

The cell trees of 40 base pairs (2435 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 741, words [29, 51]. -/
noncomputable def coverTree953 : Cover.Tree Split :=
  .cert (certificate4374)

theorem tree36_0_ok : checkTree (spec 29 51) [] coverTree953 = true := by
  tree_decide

/-- The cell tree of the base pair 742, words [30, 31]. -/
noncomputable def coverTree954 : Cover.Tree Split :=
  .cert (certificate4375)

theorem tree36_1_ok : checkTree (spec 30 31) [] coverTree954 = true := by
  tree_decide

/-- The cell tree of the base pair 743, words [30, 32]. -/
noncomputable def coverTree955 : Cover.Tree Split :=
  .cert (certificate4376)

theorem tree36_2_ok : checkTree (spec 30 32) [] coverTree955 = true := by
  tree_decide

/-- The cell tree of the base pair 744, words [30, 35]. -/
noncomputable def coverTree956 : Cover.Tree Split :=
  .cert (certificate4377)

theorem tree36_3_ok : checkTree (spec 30 35) [] coverTree956 = true := by
  tree_decide

/-- The cell tree of the base pair 745, words [30, 36]. -/
noncomputable def coverTree957 : Cover.Tree Split :=
  .cert (certificate4378)

theorem tree36_4_ok : checkTree (spec 30 36) [] coverTree957 = true := by
  tree_decide

/-- The cell tree of the base pair 746, words [30, 37]. -/
noncomputable def coverTree958 : Cover.Tree Split :=
  .cert (certificate4379)

theorem tree36_5_ok : checkTree (spec 30 37) [] coverTree958 = true := by
  tree_decide

/-- The cell tree of the base pair 747, words [30, 38]. -/
noncomputable def coverTree959 : Cover.Tree Split :=
  .cert (certificate4380)

theorem tree36_6_ok : checkTree (spec 30 38) [] coverTree959 = true := by
  tree_decide

/-- The cell tree of the base pair 748, words [30, 39]. -/
noncomputable def coverTree960 : Cover.Tree Split :=
  .cert (certificate4381)

theorem tree36_7_ok : checkTree (spec 30 39) [] coverTree960 = true := by
  tree_decide

/-- The cell tree of the base pair 749, words [30, 40]. -/
noncomputable def coverTree961 : Cover.Tree Split :=
  .cert (certificate4382)

theorem tree36_8_ok : checkTree (spec 30 40) [] coverTree961 = true := by
  tree_decide

/-- The cell tree of the base pair 750, words [30, 42]. -/
noncomputable def coverTree962 : Cover.Tree Split :=
  .cert (certificate4383)

theorem tree36_9_ok : checkTree (spec 30 42) [] coverTree962 = true := by
  tree_decide

/-- The cell tree of the base pair 751, words [30, 43]. -/
noncomputable def coverTree963 : Cover.Tree Split :=
  .cert (certificate4384)

theorem tree36_10_ok : checkTree (spec 30 43) [] coverTree963 = true := by
  tree_decide

/-- The cell tree of the base pair 752, words [30, 44]. -/
noncomputable def coverTree964 : Cover.Tree Split :=
  .cert (certificate4385)

theorem tree36_11_ok : checkTree (spec 30 44) [] coverTree964 = true := by
  tree_decide

/-- The cell tree of the base pair 753, words [30, 47]. -/
noncomputable def coverTree965 : Cover.Tree Split :=
  .cert (certificate4386)

theorem tree36_12_ok : checkTree (spec 30 47) [] coverTree965 = true := by
  tree_decide

/-- The cell tree of the base pair 754, words [30, 48]. -/
noncomputable def coverTree966 : Cover.Tree Split :=
  .cert (certificate4387)

theorem tree36_13_ok : checkTree (spec 30 48) [] coverTree966 = true := by
  tree_decide

/-- The cell tree of the base pair 755, words [30, 49]. -/
noncomputable def coverTree967 : Cover.Tree Split :=
  .cert (certificate4388)

theorem tree36_14_ok : checkTree (spec 30 49) [] coverTree967 = true := by
  tree_decide

/-- The cell tree of the base pair 756, words [31, 32]. -/
noncomputable def coverTree968 : Cover.Tree Split :=
  .cert (certificate4389)

theorem tree36_15_ok : checkTree (spec 31 32) [] coverTree968 = true := by
  tree_decide

/-- The cell tree of the base pair 757, words [31, 33]. -/
noncomputable def coverTree969 : Cover.Tree Split :=
  .cert (certificate4390)

theorem tree36_16_ok : checkTree (spec 31 33) [] coverTree969 = true := by
  tree_decide

/-- The cell tree of the base pair 758, words [31, 34]. -/
noncomputable def coverTree970 : Cover.Tree Split :=
  .cert (certificate4391)

theorem tree36_17_ok : checkTree (spec 31 34) [] coverTree970 = true := by
  tree_decide

/-- The cell tree of the base pair 759, words [31, 37]. -/
noncomputable def coverTree971 : Cover.Tree Split :=
  .cert (certificate4392)

theorem tree36_18_ok : checkTree (spec 31 37) [] coverTree971 = true := by
  tree_decide

/-- The cell tree of the base pair 760, words [31, 40]. -/
noncomputable def coverTree972 : Cover.Tree Split :=
  .cert (certificate4393)

theorem tree36_19_ok : checkTree (spec 31 40) [] coverTree972 = true := by
  tree_decide

/-- The cell tree of the base pair 761, words [31, 41]. -/
noncomputable def coverTree973 : Cover.Tree Split :=
  .cert (certificate4394)

theorem tree36_20_ok : checkTree (spec 31 41) [] coverTree973 = true := by
  tree_decide

/-- The cell tree of the base pair 762, words [31, 44]. -/
noncomputable def coverTree974 : Cover.Tree Split :=
  .cert (certificate4395)

theorem tree36_21_ok : checkTree (spec 31 44) [] coverTree974 = true := by
  tree_decide

/-- The cell tree of the base pair 763, words [31, 45]. -/
noncomputable def coverTree975 : Cover.Tree Split :=
  .cert (certificate4396)

theorem tree36_22_ok : checkTree (spec 31 45) [] coverTree975 = true := by
  tree_decide

/-- The cell tree of the base pair 764, words [31, 46]. -/
noncomputable def coverTree976 : Cover.Tree Split :=
  .cert (certificate4397)

theorem tree36_23_ok : checkTree (spec 31 46) [] coverTree976 = true := by
  tree_decide

/-- The cell tree of the base pair 765, words [31, 50]. -/
noncomputable def coverTree977 : Cover.Tree Split :=
  .cert (certificate4398)

theorem tree36_24_ok : checkTree (spec 31 50) [] coverTree977 = true := by
  tree_decide

/-- The cell tree of the base pair 766, words [31, 51]. -/
noncomputable def coverTree978 : Cover.Tree Split :=
  .cert (certificate4399)

theorem tree36_25_ok : checkTree (spec 31 51) [] coverTree978 = true := by
  tree_decide

/-- The cell tree of the base pair 767, words [32, 33]. -/
noncomputable def coverTree979 : Cover.Tree Split :=
  .cert (certificate4400)

theorem tree36_26_ok : checkTree (spec 32 33) [] coverTree979 = true := by
  tree_decide

/-- The cell tree of the base pair 768, words [32, 34]. -/
noncomputable def coverTree980 : Cover.Tree Split :=
  .cert (certificate4401)

theorem tree36_27_ok : checkTree (spec 32 34) [] coverTree980 = true := by
  tree_decide

/-- The cell tree of the base pair 769, words [32, 35]. -/
noncomputable def coverTree981 : Cover.Tree Split :=
  .cert (certificate4402)

theorem tree36_28_ok : checkTree (spec 32 35) [] coverTree981 = true := by
  tree_decide

/-- The cell tree of the base pair 770, words [32, 36]. -/
noncomputable def coverTree982 : Cover.Tree Split :=
  .cert (certificate4403)

theorem tree36_29_ok : checkTree (spec 32 36) [] coverTree982 = true := by
  tree_decide

/-- The cell tree of the base pair 771, words [32, 37]. -/
noncomputable def coverTree983 : Cover.Tree Split :=
  .cert (certificate4404)

theorem tree36_30_ok : checkTree (spec 32 37) [] coverTree983 = true := by
  tree_decide

/-- The cell tree of the base pair 772, words [32, 41]. -/
noncomputable def coverTree984 : Cover.Tree Split :=
  .cert (certificate4405)

theorem tree36_31_ok : checkTree (spec 32 41) [] coverTree984 = true := by
  tree_decide

/-- The cell tree of the base pair 773, words [32, 42]. -/
noncomputable def coverTree985 : Cover.Tree Split :=
  .cert (certificate4406)

theorem tree36_32_ok : checkTree (spec 32 42) [] coverTree985 = true := by
  tree_decide

/-- The cell tree of the base pair 774, words [32, 43]. -/
noncomputable def coverTree986 : Cover.Tree Split :=
  .cert (certificate4407)

theorem tree36_33_ok : checkTree (spec 32 43) [] coverTree986 = true := by
  tree_decide

/-- The cell tree of the base pair 775, words [32, 45]. -/
noncomputable def coverTree987 : Cover.Tree Split :=
  .cert (certificate4408)

theorem tree36_34_ok : checkTree (spec 32 45) [] coverTree987 = true := by
  tree_decide

/-- The cell tree of the base pair 776, words [32, 46]. -/
noncomputable def coverTree988 : Cover.Tree Split :=
  .cert (certificate4409)

theorem tree36_35_ok : checkTree (spec 32 46) [] coverTree988 = true := by
  tree_decide

/-- The cell tree of the base pair 777, words [32, 47]. -/
noncomputable def coverTree989 : Cover.Tree Split :=
  .cert (certificate4410)

theorem tree36_36_ok : checkTree (spec 32 47) [] coverTree989 = true := by
  tree_decide

/-- The cell tree of the base pair 778, words [32, 48]. -/
noncomputable def coverTree990 : Cover.Tree Split :=
  .cert (certificate4411)

theorem tree36_37_ok : checkTree (spec 32 48) [] coverTree990 = true := by
  tree_decide

/-- The cell tree of the base pair 779, words [32, 50]. -/
noncomputable def coverTree991 : Cover.Tree Split :=
  .cert (certificate4412)

theorem tree36_38_ok : checkTree (spec 32 50) [] coverTree991 = true := by
  tree_decide

/-- The cell tree of the base pair 780, words [32, 51]. -/
noncomputable def coverTree992 : Cover.Tree Split :=
  .cert (certificate4413)

theorem tree36_39_ok : checkTree (spec 32 51) [] coverTree992 = true := by
  tree_decide

/-- The base pairs of chunk 36 with their trees. -/
noncomputable def chunk36 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((29, 51), coverTree953),
    ((30, 31), coverTree954),
    ((30, 32), coverTree955),
    ((30, 35), coverTree956),
    ((30, 36), coverTree957),
    ((30, 37), coverTree958),
    ((30, 38), coverTree959),
    ((30, 39), coverTree960),
    ((30, 40), coverTree961),
    ((30, 42), coverTree962),
    ((30, 43), coverTree963),
    ((30, 44), coverTree964),
    ((30, 47), coverTree965),
    ((30, 48), coverTree966),
    ((30, 49), coverTree967),
    ((31, 32), coverTree968),
    ((31, 33), coverTree969),
    ((31, 34), coverTree970),
    ((31, 37), coverTree971),
    ((31, 40), coverTree972),
    ((31, 41), coverTree973),
    ((31, 44), coverTree974),
    ((31, 45), coverTree975),
    ((31, 46), coverTree976),
    ((31, 50), coverTree977),
    ((31, 51), coverTree978),
    ((32, 33), coverTree979),
    ((32, 34), coverTree980),
    ((32, 35), coverTree981),
    ((32, 36), coverTree982),
    ((32, 37), coverTree983),
    ((32, 41), coverTree984),
    ((32, 42), coverTree985),
    ((32, 43), coverTree986),
    ((32, 45), coverTree987),
    ((32, 46), coverTree988),
    ((32, 47), coverTree989),
    ((32, 48), coverTree990),
    ((32, 50), coverTree991),
    ((32, 51), coverTree992)]

theorem chunk36_ok :
    chunk36.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk36, List.all_cons, List.all_nil, tree36_0_ok, tree36_1_ok, tree36_2_ok,
      tree36_3_ok, tree36_4_ok, tree36_5_ok, tree36_6_ok, tree36_7_ok, tree36_8_ok, tree36_9_ok,
      tree36_10_ok, tree36_11_ok, tree36_12_ok, tree36_13_ok, tree36_14_ok, tree36_15_ok,
      tree36_16_ok, tree36_17_ok, tree36_18_ok, tree36_19_ok, tree36_20_ok, tree36_21_ok,
      tree36_22_ok, tree36_23_ok, tree36_24_ok, tree36_25_ok, tree36_26_ok, tree36_27_ok,
      tree36_28_ok, tree36_29_ok, tree36_30_ok, tree36_31_ok, tree36_32_ok, tree36_33_ok,
      tree36_34_ok, tree36_35_ok, tree36_36_ok, tree36_37_ok, tree36_38_ok, tree36_39_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
