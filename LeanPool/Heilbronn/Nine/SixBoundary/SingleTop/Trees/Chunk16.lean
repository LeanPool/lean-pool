/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block23

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 16

The cell trees of 22 base pairs (2480 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 275, words [8, 42]. -/
noncomputable def coverTree487 : Cover.Tree Split :=
  .cert (certificate3908)

theorem tree16_0_ok : checkTree (spec 8 42) [] coverTree487 = true := by
  tree_decide

/-- The cell tree of the base pair 276, words [8, 43]. -/
noncomputable def coverTree488 : Cover.Tree Split :=
  .cert (certificate3909)

theorem tree16_1_ok : checkTree (spec 8 43) [] coverTree488 = true := by
  tree_decide

/-- The cell tree of the base pair 277, words [8, 44]. -/
noncomputable def coverTree489 : Cover.Tree Split :=
  .cert (certificate3910)

theorem tree16_2_ok : checkTree (spec 8 44) [] coverTree489 = true := by
  tree_decide

/-- The cell tree of the base pair 278, words [8, 47]. -/
noncomputable def coverTree490 : Cover.Tree Split :=
  .cert (certificate3911)

theorem tree16_3_ok : checkTree (spec 8 47) [] coverTree490 = true := by
  tree_decide

/-- The cell tree of the base pair 279, words [8, 48]. -/
noncomputable def coverTree491 : Cover.Tree Split :=
  .cert (certificate3912)

theorem tree16_4_ok : checkTree (spec 8 48) [] coverTree491 = true := by
  tree_decide

/-- The cell tree of the base pair 280, words [8, 49]. -/
noncomputable def coverTree492 : Cover.Tree Split :=
  .cert (certificate3913)

theorem tree16_5_ok : checkTree (spec 8 49) [] coverTree492 = true := by
  tree_decide

/-- The cell tree of the base pair 281, words [9, 11]. -/
noncomputable def coverTree493 : Cover.Tree Split :=
  .cert (certificate3914)

theorem tree16_6_ok : checkTree (spec 9 11) [] coverTree493 = true := by
  tree_decide

/-- The cell tree of the base pair 282, words [9, 12]. -/
noncomputable def coverTree494 : Cover.Tree Split :=
  .cert (certificate3915)

theorem tree16_7_ok : checkTree (spec 9 12) [] coverTree494 = true := by
  tree_decide

/-- The cell tree of the base pair 283, words [9, 14]. -/
noncomputable def coverTree495 : Cover.Tree Split :=
  .cert (certificate3916)

theorem tree16_8_ok : checkTree (spec 9 14) [] coverTree495 = true := by
  tree_decide

/-- The cell tree of the base pair 284, words [9, 15]. -/
noncomputable def coverTree496 : Cover.Tree Split :=
  .cert (certificate3917)

theorem tree16_9_ok : checkTree (spec 9 15) [] coverTree496 = true := by
  tree_decide

/-- The cell tree of the base pair 285, words [9, 16]. -/
noncomputable def coverTree497 : Cover.Tree Split :=
  .cert (certificate3918)

theorem tree16_10_ok : checkTree (spec 9 16) [] coverTree497 = true := by
  tree_decide

/-- The cell tree of the base pair 286, words [9, 17]. -/
noncomputable def coverTree498 : Cover.Tree Split :=
  .cert (certificate3919)

theorem tree16_11_ok : checkTree (spec 9 17) [] coverTree498 = true := by
  tree_decide

/-- The cell tree of the base pair 287, words [9, 18]. -/
noncomputable def coverTree499 : Cover.Tree Split :=
  .cert (certificate3920)

theorem tree16_12_ok : checkTree (spec 9 18) [] coverTree499 = true := by
  tree_decide

/-- The cell tree of the base pair 288, words [9, 23]. -/
noncomputable def coverTree500 : Cover.Tree Split :=
  .cert (certificate3921)

theorem tree16_13_ok : checkTree (spec 9 23) [] coverTree500 = true := by
  tree_decide

/-- The cell tree of the base pair 289, words [9, 24]. -/
noncomputable def coverTree501 : Cover.Tree Split :=
  .cert (certificate3922)

theorem tree16_14_ok : checkTree (spec 9 24) [] coverTree501 = true := by
  tree_decide

/-- The cell tree of the base pair 290, words [9, 25]. -/
noncomputable def coverTree502 : Cover.Tree Split :=
  .cert (certificate3923)

theorem tree16_15_ok : checkTree (spec 9 25) [] coverTree502 = true := by
  tree_decide

/-- The cell tree of the base pair 291, words [9, 28]. -/
noncomputable def coverTree503 : Cover.Tree Split :=
  .cert (certificate3924)

theorem tree16_16_ok : checkTree (spec 9 28) [] coverTree503 = true := by
  tree_decide

/-- The cell tree of the base pair 292, words [9, 29]. -/
noncomputable def coverTree504 : Cover.Tree Split :=
  .cert (certificate3925)

theorem tree16_17_ok : checkTree (spec 9 29) [] coverTree504 = true := by
  tree_decide

/-- The cell tree of the base pair 293, words [9, 30]. -/
noncomputable def coverTree505 : Cover.Tree Split :=
  .cert (certificate3926)

theorem tree16_18_ok : checkTree (spec 9 30) [] coverTree505 = true := by
  tree_decide

/-- The cell tree of the base pair 294, words [9, 31]. -/
noncomputable def coverTree506 : Cover.Tree Split :=
  .cert (certificate3927)

theorem tree16_19_ok : checkTree (spec 9 31) [] coverTree506 = true := by
  tree_decide

/-- The cell tree of the base pair 295, words [9, 32]. -/
noncomputable def coverTree507 : Cover.Tree Split :=
  .cert (certificate3928)

theorem tree16_20_ok : checkTree (spec 9 32) [] coverTree507 = true := by
  tree_decide

/-- The cell tree of the base pair 296, words [9, 33]. -/
noncomputable def coverTree508 : Cover.Tree Split :=
  .cert (certificate3929)

theorem tree16_21_ok : checkTree (spec 9 33) [] coverTree508 = true := by
  tree_decide

/-- The base pairs of chunk 16 with their trees. -/
noncomputable def chunk16 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((8, 42), coverTree487),
    ((8, 43), coverTree488),
    ((8, 44), coverTree489),
    ((8, 47), coverTree490),
    ((8, 48), coverTree491),
    ((8, 49), coverTree492),
    ((9, 11), coverTree493),
    ((9, 12), coverTree494),
    ((9, 14), coverTree495),
    ((9, 15), coverTree496),
    ((9, 16), coverTree497),
    ((9, 17), coverTree498),
    ((9, 18), coverTree499),
    ((9, 23), coverTree500),
    ((9, 24), coverTree501),
    ((9, 25), coverTree502),
    ((9, 28), coverTree503),
    ((9, 29), coverTree504),
    ((9, 30), coverTree505),
    ((9, 31), coverTree506),
    ((9, 32), coverTree507),
    ((9, 33), coverTree508)]

theorem chunk16_ok :
    chunk16.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk16, List.all_cons, List.all_nil, tree16_0_ok, tree16_1_ok, tree16_2_ok,
      tree16_3_ok, tree16_4_ok, tree16_5_ok, tree16_6_ok, tree16_7_ok, tree16_8_ok, tree16_9_ok,
      tree16_10_ok, tree16_11_ok, tree16_12_ok, tree16_13_ok, tree16_14_ok, tree16_15_ok,
      tree16_16_ok, tree16_17_ok, tree16_18_ok, tree16_19_ok, tree16_20_ok, tree16_21_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
