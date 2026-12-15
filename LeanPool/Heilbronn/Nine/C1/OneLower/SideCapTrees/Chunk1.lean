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

/-! # The side cap certificates, chunk 1

Kernel checks of 60 cases (2492 terms), one theorem per case. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerHex.TreesSideCap

open Heilbronn.CertificateData

open Cover C1OneLowerHex.Model

/-- The tree of the case [1, 3, 11]. -/
noncomputable def tree83 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate490)

theorem tree83_ok : checkTree (spec true 1 3 11) [] tree83 = true := by
  tree_decide

/-- The tree of the case [1, 3, 12]. -/
noncomputable def tree84 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate491)

theorem tree84_ok : checkTree (spec true 1 3 12) [] tree84 = true := by
  tree_decide

/-- The tree of the case [1, 3, 13]. -/
noncomputable def tree85 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate492)

theorem tree85_ok : checkTree (spec true 1 3 13) [] tree85 = true := by
  tree_decide

/-- The tree of the case [1, 3, 14]. -/
noncomputable def tree86 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate493)

theorem tree86_ok : checkTree (spec true 1 3 14) [] tree86 = true := by
  tree_decide

/-- The tree of the case [1, 3, 15]. -/
noncomputable def tree87 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate494)

theorem tree87_ok : checkTree (spec true 1 3 15) [] tree87 = true := by
  tree_decide

/-- The tree of the case [1, 3, 16]. -/
noncomputable def tree88 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate495)

theorem tree88_ok : checkTree (spec true 1 3 16) [] tree88 = true := by
  tree_decide

/-- The tree of the case [1, 3, 17]. -/
noncomputable def tree89 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate496)

theorem tree89_ok : checkTree (spec true 1 3 17) [] tree89 = true := by
  tree_decide

/-- The tree of the case [1, 4, 16]. -/
noncomputable def tree90 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate497)

theorem tree90_ok : checkTree (spec true 1 4 16) [] tree90 = true := by
  tree_decide

/-- The tree of the case [1, 4, 17]. -/
noncomputable def tree91 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate498)

theorem tree91_ok : checkTree (spec true 1 4 17) [] tree91 = true := by
  tree_decide

/-- The tree of the case [1, 5, 11]. -/
noncomputable def tree92 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate499)

theorem tree92_ok : checkTree (spec true 1 5 11) [] tree92 = true := by
  tree_decide

/-- The tree of the case [1, 5, 16]. -/
noncomputable def tree93 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate500)

theorem tree93_ok : checkTree (spec true 1 5 16) [] tree93 = true := by
  tree_decide

/-- The tree of the case [1, 8, 11]. -/
noncomputable def tree94 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate501)

theorem tree94_ok : checkTree (spec true 1 8 11) [] tree94 = true := by
  tree_decide

/-- The tree of the case [1, 10, 11]. -/
noncomputable def tree95 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate502)

theorem tree95_ok : checkTree (spec true 1 10 11) [] tree95 = true := by
  tree_decide

/-- The tree of the case [1, 10, 16]. -/
noncomputable def tree96 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate503)

theorem tree96_ok : checkTree (spec true 1 10 16) [] tree96 = true := by
  tree_decide

/-- The tree of the case [2, 0, 1]. -/
noncomputable def tree97 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate504)

theorem tree97_ok : checkTree (spec true 2 0 1) [] tree97 = true := by
  tree_decide

/-- The tree of the case [2, 0, 2]. -/
noncomputable def tree98 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate505)

theorem tree98_ok : checkTree (spec true 2 0 2) [] tree98 = true := by
  tree_decide

/-- The tree of the case [2, 0, 6]. -/
noncomputable def tree99 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate506)

theorem tree99_ok : checkTree (spec true 2 0 6) [] tree99 = true := by
  tree_decide

/-- The tree of the case [2, 0, 7]. -/
noncomputable def tree100 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate507)

theorem tree100_ok : checkTree (spec true 2 0 7) [] tree100 = true := by
  tree_decide

/-- The tree of the case [2, 0, 8]. -/
noncomputable def tree101 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate508)

theorem tree101_ok : checkTree (spec true 2 0 8) [] tree101 = true := by
  tree_decide

/-- The tree of the case [2, 0, 9]. -/
noncomputable def tree102 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate509)

theorem tree102_ok : checkTree (spec true 2 0 9) [] tree102 = true := by
  tree_decide

/-- The tree of the case [2, 0, 10]. -/
noncomputable def tree103 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate510)

theorem tree103_ok : checkTree (spec true 2 0 10) [] tree103 = true := by
  tree_decide

/-- The tree of the case [2, 1, 3]. -/
noncomputable def tree104 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate511)

theorem tree104_ok : checkTree (spec true 2 1 3) [] tree104 = true := by
  tree_decide

/-- The tree of the case [2, 1, 4]. -/
noncomputable def tree105 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate512)

theorem tree105_ok : checkTree (spec true 2 1 4) [] tree105 = true := by
  tree_decide

/-- The tree of the case [2, 1, 6]. -/
noncomputable def tree106 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate513)

theorem tree106_ok : checkTree (spec true 2 1 6) [] tree106 = true := by
  tree_decide

/-- The tree of the case [2, 1, 7]. -/
noncomputable def tree107 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate514)

theorem tree107_ok : checkTree (spec true 2 1 7) [] tree107 = true := by
  tree_decide

/-- The tree of the case [2, 2, 3]. -/
noncomputable def tree108 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate515)

theorem tree108_ok : checkTree (spec true 2 2 3) [] tree108 = true := by
  tree_decide

/-- The tree of the case [2, 2, 4]. -/
noncomputable def tree109 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate516)

theorem tree109_ok : checkTree (spec true 2 2 4) [] tree109 = true := by
  tree_decide

/-- The tree of the case [2, 2, 6]. -/
noncomputable def tree110 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate517)

theorem tree110_ok : checkTree (spec true 2 2 6) [] tree110 = true := by
  tree_decide

/-- The tree of the case [2, 2, 7]. -/
noncomputable def tree111 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate518)

theorem tree111_ok : checkTree (spec true 2 2 7) [] tree111 = true := by
  tree_decide

/-- The tree of the case [2, 3, 6]. -/
noncomputable def tree112 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate519)

theorem tree112_ok : checkTree (spec true 2 3 6) [] tree112 = true := by
  tree_decide

/-- The tree of the case [2, 3, 7]. -/
noncomputable def tree113 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate520)

theorem tree113_ok : checkTree (spec true 2 3 7) [] tree113 = true := by
  tree_decide

/-- The tree of the case [2, 3, 8]. -/
noncomputable def tree114 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate521)

theorem tree114_ok : checkTree (spec true 2 3 8) [] tree114 = true := by
  tree_decide

/-- The tree of the case [2, 3, 9]. -/
noncomputable def tree115 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate522)

theorem tree115_ok : checkTree (spec true 2 3 9) [] tree115 = true := by
  tree_decide

/-- The tree of the case [2, 3, 10]. -/
noncomputable def tree116 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate523)

theorem tree116_ok : checkTree (spec true 2 3 10) [] tree116 = true := by
  tree_decide

/-- The tree of the case [2, 5, 6]. -/
noncomputable def tree117 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate524)

theorem tree117_ok : checkTree (spec true 2 5 6) [] tree117 = true := by
  tree_decide

/-- The tree of the case [2, 6, 8]. -/
noncomputable def tree118 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate525)

theorem tree118_ok : checkTree (spec true 2 6 8) [] tree118 = true := by
  tree_decide

/-- The tree of the case [2, 6, 10]. -/
noncomputable def tree119 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate526)

theorem tree119_ok : checkTree (spec true 2 6 10) [] tree119 = true := by
  tree_decide

/-- The tree of the case [3, 0, 1]. -/
noncomputable def tree120 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate527)

theorem tree120_ok : checkTree (spec true 3 0 1) [] tree120 = true := by
  tree_decide

/-- The tree of the case [3, 0, 2]. -/
noncomputable def tree121 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate528)

theorem tree121_ok : checkTree (spec true 3 0 2) [] tree121 = true := by
  tree_decide

/-- The tree of the case [3, 0, 6]. -/
noncomputable def tree122 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate529)

theorem tree122_ok : checkTree (spec true 3 0 6) [] tree122 = true := by
  tree_decide

/-- The tree of the case [3, 0, 7]. -/
noncomputable def tree123 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate530)

theorem tree123_ok : checkTree (spec true 3 0 7) [] tree123 = true := by
  tree_decide

/-- The tree of the case [3, 0, 8]. -/
noncomputable def tree124 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate531)

theorem tree124_ok : checkTree (spec true 3 0 8) [] tree124 = true := by
  tree_decide

/-- The tree of the case [3, 0, 9]. -/
noncomputable def tree125 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate532)

theorem tree125_ok : checkTree (spec true 3 0 9) [] tree125 = true := by
  tree_decide

/-- The tree of the case [3, 0, 10]. -/
noncomputable def tree126 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate533)

theorem tree126_ok : checkTree (spec true 3 0 10) [] tree126 = true := by
  tree_decide

/-- The tree of the case [3, 1, 3]. -/
noncomputable def tree127 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate534)

theorem tree127_ok : checkTree (spec true 3 1 3) [] tree127 = true := by
  tree_decide

/-- The tree of the case [3, 1, 4]. -/
noncomputable def tree128 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate535)

theorem tree128_ok : checkTree (spec true 3 1 4) [] tree128 = true := by
  tree_decide

/-- The tree of the case [3, 1, 6]. -/
noncomputable def tree129 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate536)

theorem tree129_ok : checkTree (spec true 3 1 6) [] tree129 = true := by
  tree_decide

/-- The tree of the case [3, 1, 7]. -/
noncomputable def tree130 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate537)

theorem tree130_ok : checkTree (spec true 3 1 7) [] tree130 = true := by
  tree_decide

/-- The tree of the case [3, 2, 3]. -/
noncomputable def tree131 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate538)

theorem tree131_ok : checkTree (spec true 3 2 3) [] tree131 = true := by
  tree_decide

/-- The tree of the case [3, 2, 4]. -/
noncomputable def tree132 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate539)

theorem tree132_ok : checkTree (spec true 3 2 4) [] tree132 = true := by
  tree_decide

/-- The tree of the case [3, 2, 6]. -/
noncomputable def tree133 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate540)

theorem tree133_ok : checkTree (spec true 3 2 6) [] tree133 = true := by
  tree_decide

/-- The tree of the case [3, 2, 7]. -/
noncomputable def tree134 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate541)

theorem tree134_ok : checkTree (spec true 3 2 7) [] tree134 = true := by
  tree_decide

/-- The tree of the case [3, 2, 9]. -/
noncomputable def tree135 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate542)

theorem tree135_ok : checkTree (spec true 3 2 9) [] tree135 = true := by
  tree_decide

/-- The tree of the case [3, 3, 6]. -/
noncomputable def tree136 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate543)

theorem tree136_ok : checkTree (spec true 3 3 6) [] tree136 = true := by
  tree_decide

/-- The tree of the case [3, 3, 7]. -/
noncomputable def tree137 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate544)

theorem tree137_ok : checkTree (spec true 3 3 7) [] tree137 = true := by
  tree_decide

/-- The tree of the case [3, 3, 8]. -/
noncomputable def tree138 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate545)

theorem tree138_ok : checkTree (spec true 3 3 8) [] tree138 = true := by
  tree_decide

/-- The tree of the case [3, 3, 9]. -/
noncomputable def tree139 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate546)

theorem tree139_ok : checkTree (spec true 3 3 9) [] tree139 = true := by
  tree_decide

/-- The tree of the case [3, 3, 10]. -/
noncomputable def tree140 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate547)

theorem tree140_ok : checkTree (spec true 3 3 10) [] tree140 = true := by
  tree_decide

/-- The tree of the case [3, 4, 7]. -/
noncomputable def tree141 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate548)

theorem tree141_ok : checkTree (spec true 3 4 7) [] tree141 = true := by
  tree_decide

/-- The tree of the case [3, 4, 8]. -/
noncomputable def tree142 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate549)

theorem tree142_ok : checkTree (spec true 3 4 8) [] tree142 = true := by
  tree_decide

/-- The cases of chunk 1. -/
noncomputable def chunk1 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((1, 3, 11), tree83),
    ((1, 3, 12), tree84),
    ((1, 3, 13), tree85),
    ((1, 3, 14), tree86),
    ((1, 3, 15), tree87),
    ((1, 3, 16), tree88),
    ((1, 3, 17), tree89),
    ((1, 4, 16), tree90),
    ((1, 4, 17), tree91),
    ((1, 5, 11), tree92),
    ((1, 5, 16), tree93),
    ((1, 8, 11), tree94),
    ((1, 10, 11), tree95),
    ((1, 10, 16), tree96),
    ((2, 0, 1), tree97),
    ((2, 0, 2), tree98),
    ((2, 0, 6), tree99),
    ((2, 0, 7), tree100),
    ((2, 0, 8), tree101),
    ((2, 0, 9), tree102),
    ((2, 0, 10), tree103),
    ((2, 1, 3), tree104),
    ((2, 1, 4), tree105),
    ((2, 1, 6), tree106),
    ((2, 1, 7), tree107),
    ((2, 2, 3), tree108),
    ((2, 2, 4), tree109),
    ((2, 2, 6), tree110),
    ((2, 2, 7), tree111),
    ((2, 3, 6), tree112),
    ((2, 3, 7), tree113),
    ((2, 3, 8), tree114),
    ((2, 3, 9), tree115),
    ((2, 3, 10), tree116),
    ((2, 5, 6), tree117),
    ((2, 6, 8), tree118),
    ((2, 6, 10), tree119),
    ((3, 0, 1), tree120),
    ((3, 0, 2), tree121),
    ((3, 0, 6), tree122),
    ((3, 0, 7), tree123),
    ((3, 0, 8), tree124),
    ((3, 0, 9), tree125),
    ((3, 0, 10), tree126),
    ((3, 1, 3), tree127),
    ((3, 1, 4), tree128),
    ((3, 1, 6), tree129),
    ((3, 1, 7), tree130),
    ((3, 2, 3), tree131),
    ((3, 2, 4), tree132),
    ((3, 2, 6), tree133),
    ((3, 2, 7), tree134),
    ((3, 2, 9), tree135),
    ((3, 3, 6), tree136),
    ((3, 3, 7), tree137),
    ((3, 3, 8), tree138),
    ((3, 3, 9), tree139),
    ((3, 3, 10), tree140),
    ((3, 4, 7), tree141),
    ((3, 4, 8), tree142)]

theorem chunk1_ok : ∀ p ∈ chunk1,
    checkTree (spec true p.1.1 p.1.2.1 p.1.2.2) [] p.2 = true := by
  intro p hp
  simp only [chunk1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
  exacts [tree83_ok, tree84_ok, tree85_ok, tree86_ok, tree87_ok, tree88_ok, tree89_ok, tree90_ok,
      tree91_ok, tree92_ok, tree93_ok, tree94_ok, tree95_ok, tree96_ok, tree97_ok, tree98_ok,
      tree99_ok, tree100_ok, tree101_ok, tree102_ok, tree103_ok, tree104_ok, tree105_ok,
      tree106_ok, tree107_ok, tree108_ok, tree109_ok, tree110_ok, tree111_ok, tree112_ok,
      tree113_ok, tree114_ok, tree115_ok, tree116_ok, tree117_ok, tree118_ok, tree119_ok,
      tree120_ok, tree121_ok, tree122_ok, tree123_ok, tree124_ok, tree125_ok, tree126_ok,
      tree127_ok, tree128_ok, tree129_ok, tree130_ok, tree131_ok, tree132_ok, tree133_ok,
      tree134_ok, tree135_ok, tree136_ok, tree137_ok, tree138_ok, tree139_ok, tree140_ok,
      tree141_ok, tree142_ok]

end Heilbronn.Nine.C1OneLowerHex.TreesSideCap
