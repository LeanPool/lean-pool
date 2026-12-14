/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block5
public import LeanPool.Heilbronn.Nine.CertificateData.Block6

public import LeanPool.Heilbronn.Nine.C1.OneLower.HexModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # The top cap certificates, chunk 2

Kernel checks of 31 cases (2481 terms), one theorem per case. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerHex.TreesTopCap

open Heilbronn.CertificateData

open Cover C1OneLowerHex.Model

/-- The tree of the case [1, 0, 13]. -/
noncomputable def tree76 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate639)

theorem tree76_ok : checkTree (spec false 1 0 13) [] tree76 = true := by
  tree_decide

/-- The tree of the case [1, 0, 14]. -/
noncomputable def tree77 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate640)

theorem tree77_ok : checkTree (spec false 1 0 14) [] tree77 = true := by
  tree_decide

/-- The tree of the case [1, 0, 15]. -/
noncomputable def tree78 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate641)

theorem tree78_ok : checkTree (spec false 1 0 15) [] tree78 = true := by
  tree_decide

/-- The tree of the case [1, 0, 16]. -/
noncomputable def tree79 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate642)

theorem tree79_ok : checkTree (spec false 1 0 16) [] tree79 = true := by
  tree_decide

/-- The tree of the case [1, 0, 17]. -/
noncomputable def tree80 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate643)

theorem tree80_ok : checkTree (spec false 1 0 17) [] tree80 = true := by
  tree_decide

/-- The tree of the case [1, 1, 9]. -/
noncomputable def tree81 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate644)

theorem tree81_ok : checkTree (spec false 1 1 9) [] tree81 = true := by
  tree_decide

/-- The tree of the case [1, 1, 10]. -/
noncomputable def tree82 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate645)

theorem tree82_ok : checkTree (spec false 1 1 10) [] tree82 = true := by
  tree_decide

/-- The tree of the case [1, 1, 12]. -/
noncomputable def tree83 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate646)

theorem tree83_ok : checkTree (spec false 1 1 12) [] tree83 = true := by
  tree_decide

/-- The tree of the case [1, 1, 13]. -/
noncomputable def tree84 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate647)

theorem tree84_ok : checkTree (spec false 1 1 13) [] tree84 = true := by
  tree_decide

/-- The tree of the case [1, 1, 14]. -/
noncomputable def tree85 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate648)

theorem tree85_ok : checkTree (spec false 1 1 14) [] tree85 = true := by
  tree_decide

/-- The tree of the case [1, 1, 15]. -/
noncomputable def tree86 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate649)

theorem tree86_ok : checkTree (spec false 1 1 15) [] tree86 = true := by
  tree_decide

/-- The tree of the case [1, 1, 16]. -/
noncomputable def tree87 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate650)

theorem tree87_ok : checkTree (spec false 1 1 16) [] tree87 = true := by
  tree_decide

/-- The tree of the case [1, 1, 17]. -/
noncomputable def tree88 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate651)

theorem tree88_ok : checkTree (spec false 1 1 17) [] tree88 = true := by
  tree_decide

/-- The tree of the case [1, 2, 3]. -/
noncomputable def tree89 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate652)

theorem tree89_ok : checkTree (spec false 1 2 3) [] tree89 = true := by
  tree_decide

/-- The tree of the case [1, 2, 9]. -/
noncomputable def tree90 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate653)

theorem tree90_ok : checkTree (spec false 1 2 9) [] tree90 = true := by
  tree_decide

/-- The tree of the case [1, 2, 10]. -/
noncomputable def tree91 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate654)

theorem tree91_ok : checkTree (spec false 1 2 10) [] tree91 = true := by
  tree_decide

/-- The tree of the case [1, 2, 15]. -/
noncomputable def tree92 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate655)

theorem tree92_ok : checkTree (spec false 1 2 15) [] tree92 = true := by
  tree_decide

/-- The tree of the case [1, 2, 16]. -/
noncomputable def tree93 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate656)

theorem tree93_ok : checkTree (spec false 1 2 16) [] tree93 = true := by
  tree_decide

/-- The tree of the case [1, 3, 17]. -/
noncomputable def tree94 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate657)

theorem tree94_ok : checkTree (spec false 1 3 17) [] tree94 = true := by
  tree_decide

/-- The tree of the case [1, 4, 15]. -/
noncomputable def tree95 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate658)

theorem tree95_ok : checkTree (spec false 1 4 15) [] tree95 = true := by
  tree_decide

/-- The tree of the case [1, 4, 16]. -/
noncomputable def tree96 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate659)

theorem tree96_ok : checkTree (spec false 1 4 16) [] tree96 = true := by
  tree_decide

/-- The tree of the case [1, 5, 17]. -/
noncomputable def tree97 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate660)

theorem tree97_ok : checkTree (spec false 1 5 17) [] tree97 = true := by
  tree_decide

/-- The tree of the case [1, 6, 15]. -/
noncomputable def tree98 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate661)

theorem tree98_ok : checkTree (spec false 1 6 15) [] tree98 = true := by
  tree_decide

/-- The tree of the case [1, 6, 16]. -/
noncomputable def tree99 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate662)

theorem tree99_ok : checkTree (spec false 1 6 16) [] tree99 = true := by
  tree_decide

/-- The tree of the case [1, 8, 15]. -/
noncomputable def tree100 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate663)

theorem tree100_ok : checkTree (spec false 1 8 15) [] tree100 = true := by
  tree_decide

/-- The tree of the case [1, 8, 16]. -/
noncomputable def tree101 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate664)

theorem tree101_ok : checkTree (spec false 1 8 16) [] tree101 = true := by
  tree_decide

/-- The tree of the case [1, 9, 17]. -/
noncomputable def tree102 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate665)

theorem tree102_ok : checkTree (spec false 1 9 17) [] tree102 = true := by
  tree_decide

/-- The tree of the case [1, 10, 17]. -/
noncomputable def tree103 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate666)

theorem tree103_ok : checkTree (spec false 1 10 17) [] tree103 = true := by
  tree_decide

/-- The tree of the case [1, 11, 15]. -/
noncomputable def tree104 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate667)

theorem tree104_ok : checkTree (spec false 1 11 15) [] tree104 = true := by
  tree_decide

/-- The tree of the case [1, 11, 16]. -/
noncomputable def tree105 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate668)

theorem tree105_ok : checkTree (spec false 1 11 16) [] tree105 = true := by
  tree_decide

/-- The tree of the case [1, 14, 15]. -/
noncomputable def tree106 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate669)

theorem tree106_ok : checkTree (spec false 1 14 15) [] tree106 = true := by
  tree_decide

/-- The cases of chunk 2. -/
noncomputable def chunk2 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((1, 0, 13), tree76),
    ((1, 0, 14), tree77),
    ((1, 0, 15), tree78),
    ((1, 0, 16), tree79),
    ((1, 0, 17), tree80),
    ((1, 1, 9), tree81),
    ((1, 1, 10), tree82),
    ((1, 1, 12), tree83),
    ((1, 1, 13), tree84),
    ((1, 1, 14), tree85),
    ((1, 1, 15), tree86),
    ((1, 1, 16), tree87),
    ((1, 1, 17), tree88),
    ((1, 2, 3), tree89),
    ((1, 2, 9), tree90),
    ((1, 2, 10), tree91),
    ((1, 2, 15), tree92),
    ((1, 2, 16), tree93),
    ((1, 3, 17), tree94),
    ((1, 4, 15), tree95),
    ((1, 4, 16), tree96),
    ((1, 5, 17), tree97),
    ((1, 6, 15), tree98),
    ((1, 6, 16), tree99),
    ((1, 8, 15), tree100),
    ((1, 8, 16), tree101),
    ((1, 9, 17), tree102),
    ((1, 10, 17), tree103),
    ((1, 11, 15), tree104),
    ((1, 11, 16), tree105),
    ((1, 14, 15), tree106)]

theorem chunk2_ok : ∀ p ∈ chunk2,
    checkTree (spec false p.1.1 p.1.2.1 p.1.2.2) [] p.2 = true := by
  intro p hp
  simp only [chunk2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  exacts [tree76_ok, tree77_ok, tree78_ok, tree79_ok, tree80_ok, tree81_ok, tree82_ok, tree83_ok,
      tree84_ok, tree85_ok, tree86_ok, tree87_ok, tree88_ok, tree89_ok, tree90_ok, tree91_ok,
      tree92_ok, tree93_ok, tree94_ok, tree95_ok, tree96_ok, tree97_ok, tree98_ok, tree99_ok,
      tree100_ok, tree101_ok, tree102_ok, tree103_ok, tree104_ok, tree105_ok, tree106_ok]

end Heilbronn.Nine.C1OneLowerHex.TreesTopCap
