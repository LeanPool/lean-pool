/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block5

public import LeanPool.Heilbronn.Nine.C1.OneLower.HexModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # The top cap certificates, chunk 0

Kernel checks of 49 cases (2460 terms), one theorem per case. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerHex.TreesTopCap

open Heilbronn.CertificateData

open Cover C1OneLowerHex.Model

/-- The tree of the case [0, 0, 5]. -/
noncomputable def tree0 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate560)

theorem tree0_ok : checkTree (spec false 0 0 5) [] tree0 = true := by
  tree_decide

/-- The tree of the case [0, 0, 7]. -/
noncomputable def tree1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate561)

theorem tree1_ok : checkTree (spec false 0 0 7) [] tree1 = true := by
  tree_decide

/-- The tree of the case [0, 0, 8]. -/
noncomputable def tree2 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate562)

theorem tree2_ok : checkTree (spec false 0 0 8) [] tree2 = true := by
  tree_decide

/-- The tree of the case [0, 0, 9]. -/
noncomputable def tree3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate563)

theorem tree3_ok : checkTree (spec false 0 0 9) [] tree3 = true := by
  tree_decide

/-- The tree of the case [0, 0, 10]. -/
noncomputable def tree4 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate564)

theorem tree4_ok : checkTree (spec false 0 0 10) [] tree4 = true := by
  tree_decide

/-- The tree of the case [0, 0, 12]. -/
noncomputable def tree5 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate565)

theorem tree5_ok : checkTree (spec false 0 0 12) [] tree5 = true := by
  tree_decide

/-- The tree of the case [0, 0, 13]. -/
noncomputable def tree6 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate566)

theorem tree6_ok : checkTree (spec false 0 0 13) [] tree6 = true := by
  tree_decide

/-- The tree of the case [0, 0, 14]. -/
noncomputable def tree7 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate567)

theorem tree7_ok : checkTree (spec false 0 0 14) [] tree7 = true := by
  tree_decide

/-- The tree of the case [0, 0, 15]. -/
noncomputable def tree8 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate568)

theorem tree8_ok : checkTree (spec false 0 0 15) [] tree8 = true := by
  tree_decide

/-- The tree of the case [0, 0, 16]. -/
noncomputable def tree9 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate569)

theorem tree9_ok : checkTree (spec false 0 0 16) [] tree9 = true := by
  tree_decide

/-- The tree of the case [0, 0, 17]. -/
noncomputable def tree10 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate570)

theorem tree10_ok : checkTree (spec false 0 0 17) [] tree10 = true := by
  tree_decide

/-- The tree of the case [0, 1, 9]. -/
noncomputable def tree11 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate571)

theorem tree11_ok : checkTree (spec false 0 1 9) [] tree11 = true := by
  tree_decide

/-- The tree of the case [0, 1, 10]. -/
noncomputable def tree12 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate572)

theorem tree12_ok : checkTree (spec false 0 1 10) [] tree12 = true := by
  tree_decide

/-- The tree of the case [0, 1, 12]. -/
noncomputable def tree13 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate573)

theorem tree13_ok : checkTree (spec false 0 1 12) [] tree13 = true := by
  tree_decide

/-- The tree of the case [0, 1, 13]. -/
noncomputable def tree14 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate574)

theorem tree14_ok : checkTree (spec false 0 1 13) [] tree14 = true := by
  tree_decide

/-- The tree of the case [0, 1, 14]. -/
noncomputable def tree15 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate575)

theorem tree15_ok : checkTree (spec false 0 1 14) [] tree15 = true := by
  tree_decide

/-- The tree of the case [0, 1, 15]. -/
noncomputable def tree16 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate576)

theorem tree16_ok : checkTree (spec false 0 1 15) [] tree16 = true := by
  tree_decide

/-- The tree of the case [0, 1, 16]. -/
noncomputable def tree17 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate577)

theorem tree17_ok : checkTree (spec false 0 1 16) [] tree17 = true := by
  tree_decide

/-- The tree of the case [0, 1, 17]. -/
noncomputable def tree18 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate578)

theorem tree18_ok : checkTree (spec false 0 1 17) [] tree18 = true := by
  tree_decide

/-- The tree of the case [0, 2, 3]. -/
noncomputable def tree19 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate579)

theorem tree19_ok : checkTree (spec false 0 2 3) [] tree19 = true := by
  tree_decide

/-- The tree of the case [0, 2, 9]. -/
noncomputable def tree20 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate580)

theorem tree20_ok : checkTree (spec false 0 2 9) [] tree20 = true := by
  tree_decide

/-- The tree of the case [0, 2, 10]. -/
noncomputable def tree21 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate581)

theorem tree21_ok : checkTree (spec false 0 2 10) [] tree21 = true := by
  tree_decide

/-- The tree of the case [0, 2, 15]. -/
noncomputable def tree22 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate582)

theorem tree22_ok : checkTree (spec false 0 2 15) [] tree22 = true := by
  tree_decide

/-- The tree of the case [0, 2, 16]. -/
noncomputable def tree23 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate583)

theorem tree23_ok : checkTree (spec false 0 2 16) [] tree23 = true := by
  tree_decide

/-- The tree of the case [0, 3, 8]. -/
noncomputable def tree24 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate584)

theorem tree24_ok : checkTree (spec false 0 3 8) [] tree24 = true := by
  tree_decide

/-- The tree of the case [0, 3, 14]. -/
noncomputable def tree25 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate585)

theorem tree25_ok : checkTree (spec false 0 3 14) [] tree25 = true := by
  tree_decide

/-- The tree of the case [0, 3, 17]. -/
noncomputable def tree26 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate586)

theorem tree26_ok : checkTree (spec false 0 3 17) [] tree26 = true := by
  tree_decide

/-- The tree of the case [0, 4, 5]. -/
noncomputable def tree27 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate587)

theorem tree27_ok : checkTree (spec false 0 4 5) [] tree27 = true := by
  tree_decide

/-- The tree of the case [0, 4, 7]. -/
noncomputable def tree28 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate588)

theorem tree28_ok : checkTree (spec false 0 4 7) [] tree28 = true := by
  tree_decide

/-- The tree of the case [0, 4, 8]. -/
noncomputable def tree29 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate589)

theorem tree29_ok : checkTree (spec false 0 4 8) [] tree29 = true := by
  tree_decide

/-- The tree of the case [0, 4, 9]. -/
noncomputable def tree30 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate590)

theorem tree30_ok : checkTree (spec false 0 4 9) [] tree30 = true := by
  tree_decide

/-- The tree of the case [0, 4, 10]. -/
noncomputable def tree31 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate591)

theorem tree31_ok : checkTree (spec false 0 4 10) [] tree31 = true := by
  tree_decide

/-- The tree of the case [0, 4, 12]. -/
noncomputable def tree32 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate592)

theorem tree32_ok : checkTree (spec false 0 4 12) [] tree32 = true := by
  tree_decide

/-- The tree of the case [0, 4, 13]. -/
noncomputable def tree33 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate593)

theorem tree33_ok : checkTree (spec false 0 4 13) [] tree33 = true := by
  tree_decide

/-- The tree of the case [0, 4, 14]. -/
noncomputable def tree34 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate594)

theorem tree34_ok : checkTree (spec false 0 4 14) [] tree34 = true := by
  tree_decide

/-- The tree of the case [0, 4, 15]. -/
noncomputable def tree35 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate595)

theorem tree35_ok : checkTree (spec false 0 4 15) [] tree35 = true := by
  tree_decide

/-- The tree of the case [0, 4, 16]. -/
noncomputable def tree36 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate596)

theorem tree36_ok : checkTree (spec false 0 4 16) [] tree36 = true := by
  tree_decide

/-- The tree of the case [0, 4, 17]. -/
noncomputable def tree37 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate597)

theorem tree37_ok : checkTree (spec false 0 4 17) [] tree37 = true := by
  tree_decide

/-- The tree of the case [0, 5, 11]. -/
noncomputable def tree38 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate598)

theorem tree38_ok : checkTree (spec false 0 5 11) [] tree38 = true := by
  tree_decide

/-- The tree of the case [0, 5, 14]. -/
noncomputable def tree39 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate599)

theorem tree39_ok : checkTree (spec false 0 5 14) [] tree39 = true := by
  tree_decide

/-- The tree of the case [0, 5, 17]. -/
noncomputable def tree40 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate600)

theorem tree40_ok : checkTree (spec false 0 5 17) [] tree40 = true := by
  tree_decide

/-- The tree of the case [0, 6, 9]. -/
noncomputable def tree41 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate601)

theorem tree41_ok : checkTree (spec false 0 6 9) [] tree41 = true := by
  tree_decide

/-- The tree of the case [0, 6, 10]. -/
noncomputable def tree42 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate602)

theorem tree42_ok : checkTree (spec false 0 6 10) [] tree42 = true := by
  tree_decide

/-- The tree of the case [0, 6, 12]. -/
noncomputable def tree43 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate603)

theorem tree43_ok : checkTree (spec false 0 6 12) [] tree43 = true := by
  tree_decide

/-- The tree of the case [0, 6, 13]. -/
noncomputable def tree44 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate604)

theorem tree44_ok : checkTree (spec false 0 6 13) [] tree44 = true := by
  tree_decide

/-- The tree of the case [0, 6, 14]. -/
noncomputable def tree45 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate605)

theorem tree45_ok : checkTree (spec false 0 6 14) [] tree45 = true := by
  tree_decide

/-- The tree of the case [0, 6, 15]. -/
noncomputable def tree46 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate606)

theorem tree46_ok : checkTree (spec false 0 6 15) [] tree46 = true := by
  tree_decide

/-- The tree of the case [0, 6, 16]. -/
noncomputable def tree47 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate607)

theorem tree47_ok : checkTree (spec false 0 6 16) [] tree47 = true := by
  tree_decide

/-- The tree of the case [0, 6, 17]. -/
noncomputable def tree48 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate608)

theorem tree48_ok : checkTree (spec false 0 6 17) [] tree48 = true := by
  tree_decide

/-- The cases of chunk 0. -/
noncomputable def chunk0 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((0, 0, 5), tree0),
    ((0, 0, 7), tree1),
    ((0, 0, 8), tree2),
    ((0, 0, 9), tree3),
    ((0, 0, 10), tree4),
    ((0, 0, 12), tree5),
    ((0, 0, 13), tree6),
    ((0, 0, 14), tree7),
    ((0, 0, 15), tree8),
    ((0, 0, 16), tree9),
    ((0, 0, 17), tree10),
    ((0, 1, 9), tree11),
    ((0, 1, 10), tree12),
    ((0, 1, 12), tree13),
    ((0, 1, 13), tree14),
    ((0, 1, 14), tree15),
    ((0, 1, 15), tree16),
    ((0, 1, 16), tree17),
    ((0, 1, 17), tree18),
    ((0, 2, 3), tree19),
    ((0, 2, 9), tree20),
    ((0, 2, 10), tree21),
    ((0, 2, 15), tree22),
    ((0, 2, 16), tree23),
    ((0, 3, 8), tree24),
    ((0, 3, 14), tree25),
    ((0, 3, 17), tree26),
    ((0, 4, 5), tree27),
    ((0, 4, 7), tree28),
    ((0, 4, 8), tree29),
    ((0, 4, 9), tree30),
    ((0, 4, 10), tree31),
    ((0, 4, 12), tree32),
    ((0, 4, 13), tree33),
    ((0, 4, 14), tree34),
    ((0, 4, 15), tree35),
    ((0, 4, 16), tree36),
    ((0, 4, 17), tree37),
    ((0, 5, 11), tree38),
    ((0, 5, 14), tree39),
    ((0, 5, 17), tree40),
    ((0, 6, 9), tree41),
    ((0, 6, 10), tree42),
    ((0, 6, 12), tree43),
    ((0, 6, 13), tree44),
    ((0, 6, 14), tree45),
    ((0, 6, 15), tree46),
    ((0, 6, 16), tree47),
    ((0, 6, 17), tree48)]

theorem chunk0_ok : ∀ p ∈ chunk0,
    checkTree (spec false p.1.1 p.1.2.1 p.1.2.2) [] p.2 = true := by
  intro p hp
  simp only [chunk0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  exacts [tree0_ok, tree1_ok, tree2_ok, tree3_ok, tree4_ok, tree5_ok, tree6_ok, tree7_ok,
      tree8_ok, tree9_ok, tree10_ok, tree11_ok, tree12_ok, tree13_ok, tree14_ok, tree15_ok,
      tree16_ok, tree17_ok, tree18_ok, tree19_ok, tree20_ok, tree21_ok, tree22_ok, tree23_ok,
      tree24_ok, tree25_ok, tree26_ok, tree27_ok, tree28_ok, tree29_ok, tree30_ok, tree31_ok,
      tree32_ok, tree33_ok, tree34_ok, tree35_ok, tree36_ok, tree37_ok, tree38_ok, tree39_ok,
      tree40_ok, tree41_ok, tree42_ok, tree43_ok, tree44_ok, tree45_ok, tree46_ok, tree47_ok,
      tree48_ok]

end Heilbronn.Nine.C1OneLowerHex.TreesTopCap
