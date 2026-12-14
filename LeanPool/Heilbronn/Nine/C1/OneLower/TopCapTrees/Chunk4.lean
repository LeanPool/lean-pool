/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block6

public import LeanPool.Heilbronn.Nine.C1.OneLower.HexModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # The top cap certificates, chunk 4

Kernel checks of 47 cases (2470 terms), one theorem per case. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerHex.TreesTopCap

open Heilbronn.CertificateData

open Cover C1OneLowerHex.Model

/-- The tree of the case [3, 0, 8]. -/
noncomputable def tree152 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate715)

theorem tree152_ok : checkTree (spec false 3 0 8) [] tree152 = true := by
  tree_decide

/-- The tree of the case [3, 0, 9]. -/
noncomputable def tree153 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate716)

theorem tree153_ok : checkTree (spec false 3 0 9) [] tree153 = true := by
  tree_decide

/-- The tree of the case [3, 0, 10]. -/
noncomputable def tree154 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate717)

theorem tree154_ok : checkTree (spec false 3 0 10) [] tree154 = true := by
  tree_decide

/-- The tree of the case [3, 0, 12]. -/
noncomputable def tree155 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate718)

theorem tree155_ok : checkTree (spec false 3 0 12) [] tree155 = true := by
  tree_decide

/-- The tree of the case [3, 0, 13]. -/
noncomputable def tree156 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate719)

theorem tree156_ok : checkTree (spec false 3 0 13) [] tree156 = true := by
  tree_decide

/-- The tree of the case [3, 0, 14]. -/
noncomputable def tree157 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate720)

theorem tree157_ok : checkTree (spec false 3 0 14) [] tree157 = true := by
  tree_decide

/-- The tree of the case [3, 1, 2]. -/
noncomputable def tree158 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate721)

theorem tree158_ok : checkTree (spec false 3 1 2) [] tree158 = true := by
  tree_decide

/-- The tree of the case [3, 1, 5]. -/
noncomputable def tree159 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate722)

theorem tree159_ok : checkTree (spec false 3 1 5) [] tree159 = true := by
  tree_decide

/-- The tree of the case [3, 1, 7]. -/
noncomputable def tree160 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate723)

theorem tree160_ok : checkTree (spec false 3 1 7) [] tree160 = true := by
  tree_decide

/-- The tree of the case [3, 1, 8]. -/
noncomputable def tree161 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate724)

theorem tree161_ok : checkTree (spec false 3 1 8) [] tree161 = true := by
  tree_decide

/-- The tree of the case [3, 1, 9]. -/
noncomputable def tree162 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate725)

theorem tree162_ok : checkTree (spec false 3 1 9) [] tree162 = true := by
  tree_decide

/-- The tree of the case [3, 1, 10]. -/
noncomputable def tree163 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate726)

theorem tree163_ok : checkTree (spec false 3 1 10) [] tree163 = true := by
  tree_decide

/-- The tree of the case [3, 1, 12]. -/
noncomputable def tree164 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate727)

theorem tree164_ok : checkTree (spec false 3 1 12) [] tree164 = true := by
  tree_decide

/-- The tree of the case [3, 1, 13]. -/
noncomputable def tree165 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate728)

theorem tree165_ok : checkTree (spec false 3 1 13) [] tree165 = true := by
  tree_decide

/-- The tree of the case [3, 1, 14]. -/
noncomputable def tree166 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate729)

theorem tree166_ok : checkTree (spec false 3 1 14) [] tree166 = true := by
  tree_decide

/-- The tree of the case [3, 2, 3]. -/
noncomputable def tree167 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate730)

theorem tree167_ok : checkTree (spec false 3 2 3) [] tree167 = true := by
  tree_decide

/-- The tree of the case [3, 2, 5]. -/
noncomputable def tree168 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate731)

theorem tree168_ok : checkTree (spec false 3 2 5) [] tree168 = true := by
  tree_decide

/-- The tree of the case [3, 2, 7]. -/
noncomputable def tree169 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate732)

theorem tree169_ok : checkTree (spec false 3 2 7) [] tree169 = true := by
  tree_decide

/-- The tree of the case [3, 2, 9]. -/
noncomputable def tree170 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate733)

theorem tree170_ok : checkTree (spec false 3 2 9) [] tree170 = true := by
  tree_decide

/-- The tree of the case [3, 2, 10]. -/
noncomputable def tree171 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate734)

theorem tree171_ok : checkTree (spec false 3 2 10) [] tree171 = true := by
  tree_decide

/-- The tree of the case [3, 2, 12]. -/
noncomputable def tree172 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate735)

theorem tree172_ok : checkTree (spec false 3 2 12) [] tree172 = true := by
  tree_decide

/-- The tree of the case [3, 2, 13]. -/
noncomputable def tree173 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate736)

theorem tree173_ok : checkTree (spec false 3 2 13) [] tree173 = true := by
  tree_decide

/-- The tree of the case [3, 3, 8]. -/
noncomputable def tree174 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate737)

theorem tree174_ok : checkTree (spec false 3 3 8) [] tree174 = true := by
  tree_decide

/-- The tree of the case [3, 3, 14]. -/
noncomputable def tree175 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate738)

theorem tree175_ok : checkTree (spec false 3 3 14) [] tree175 = true := by
  tree_decide

/-- The tree of the case [3, 4, 5]. -/
noncomputable def tree176 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate739)

theorem tree176_ok : checkTree (spec false 3 4 5) [] tree176 = true := by
  tree_decide

/-- The tree of the case [3, 4, 7]. -/
noncomputable def tree177 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate740)

theorem tree177_ok : checkTree (spec false 3 4 7) [] tree177 = true := by
  tree_decide

/-- The tree of the case [3, 4, 9]. -/
noncomputable def tree178 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate741)

theorem tree178_ok : checkTree (spec false 3 4 9) [] tree178 = true := by
  tree_decide

/-- The tree of the case [3, 4, 10]. -/
noncomputable def tree179 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate742)

theorem tree179_ok : checkTree (spec false 3 4 10) [] tree179 = true := by
  tree_decide

/-- The tree of the case [3, 4, 12]. -/
noncomputable def tree180 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate743)

theorem tree180_ok : checkTree (spec false 3 4 12) [] tree180 = true := by
  tree_decide

/-- The tree of the case [3, 4, 13]. -/
noncomputable def tree181 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate744)

theorem tree181_ok : checkTree (spec false 3 4 13) [] tree181 = true := by
  tree_decide

/-- The tree of the case [3, 5, 6]. -/
noncomputable def tree182 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate745)

theorem tree182_ok : checkTree (spec false 3 5 6) [] tree182 = true := by
  tree_decide

/-- The tree of the case [3, 5, 8]. -/
noncomputable def tree183 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate746)

theorem tree183_ok : checkTree (spec false 3 5 8) [] tree183 = true := by
  tree_decide

/-- The tree of the case [3, 5, 11]. -/
noncomputable def tree184 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate747)

theorem tree184_ok : checkTree (spec false 3 5 11) [] tree184 = true := by
  tree_decide

/-- The tree of the case [3, 5, 14]. -/
noncomputable def tree185 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate748)

theorem tree185_ok : checkTree (spec false 3 5 14) [] tree185 = true := by
  tree_decide

/-- The tree of the case [3, 6, 7]. -/
noncomputable def tree186 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate749)

theorem tree186_ok : checkTree (spec false 3 6 7) [] tree186 = true := by
  tree_decide

/-- The tree of the case [3, 6, 9]. -/
noncomputable def tree187 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate750)

theorem tree187_ok : checkTree (spec false 3 6 9) [] tree187 = true := by
  tree_decide

/-- The tree of the case [3, 6, 10]. -/
noncomputable def tree188 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate751)

theorem tree188_ok : checkTree (spec false 3 6 10) [] tree188 = true := by
  tree_decide

/-- The tree of the case [3, 6, 12]. -/
noncomputable def tree189 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate752)

theorem tree189_ok : checkTree (spec false 3 6 12) [] tree189 = true := by
  tree_decide

/-- The tree of the case [3, 6, 13]. -/
noncomputable def tree190 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate753)

theorem tree190_ok : checkTree (spec false 3 6 13) [] tree190 = true := by
  tree_decide

/-- The tree of the case [3, 7, 8]. -/
noncomputable def tree191 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate754)

theorem tree191_ok : checkTree (spec false 3 7 8) [] tree191 = true := by
  tree_decide

/-- The tree of the case [3, 7, 11]. -/
noncomputable def tree192 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate755)

theorem tree192_ok : checkTree (spec false 3 7 11) [] tree192 = true := by
  tree_decide

/-- The tree of the case [3, 7, 14]. -/
noncomputable def tree193 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate756)

theorem tree193_ok : checkTree (spec false 3 7 14) [] tree193 = true := by
  tree_decide

/-- The tree of the case [3, 8, 9]. -/
noncomputable def tree194 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate757)

theorem tree194_ok : checkTree (spec false 3 8 9) [] tree194 = true := by
  tree_decide

/-- The tree of the case [3, 8, 10]. -/
noncomputable def tree195 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate758)

theorem tree195_ok : checkTree (spec false 3 8 10) [] tree195 = true := by
  tree_decide

/-- The tree of the case [3, 8, 12]. -/
noncomputable def tree196 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate759)

theorem tree196_ok : checkTree (spec false 3 8 12) [] tree196 = true := by
  tree_decide

/-- The tree of the case [3, 8, 13]. -/
noncomputable def tree197 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate760)

theorem tree197_ok : checkTree (spec false 3 8 13) [] tree197 = true := by
  tree_decide

/-- The tree of the case [3, 9, 11]. -/
noncomputable def tree198 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate761)

theorem tree198_ok : checkTree (spec false 3 9 11) [] tree198 = true := by
  tree_decide

/-- The cases of chunk 4. -/
noncomputable def chunk4 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((3, 0, 8), tree152),
    ((3, 0, 9), tree153),
    ((3, 0, 10), tree154),
    ((3, 0, 12), tree155),
    ((3, 0, 13), tree156),
    ((3, 0, 14), tree157),
    ((3, 1, 2), tree158),
    ((3, 1, 5), tree159),
    ((3, 1, 7), tree160),
    ((3, 1, 8), tree161),
    ((3, 1, 9), tree162),
    ((3, 1, 10), tree163),
    ((3, 1, 12), tree164),
    ((3, 1, 13), tree165),
    ((3, 1, 14), tree166),
    ((3, 2, 3), tree167),
    ((3, 2, 5), tree168),
    ((3, 2, 7), tree169),
    ((3, 2, 9), tree170),
    ((3, 2, 10), tree171),
    ((3, 2, 12), tree172),
    ((3, 2, 13), tree173),
    ((3, 3, 8), tree174),
    ((3, 3, 14), tree175),
    ((3, 4, 5), tree176),
    ((3, 4, 7), tree177),
    ((3, 4, 9), tree178),
    ((3, 4, 10), tree179),
    ((3, 4, 12), tree180),
    ((3, 4, 13), tree181),
    ((3, 5, 6), tree182),
    ((3, 5, 8), tree183),
    ((3, 5, 11), tree184),
    ((3, 5, 14), tree185),
    ((3, 6, 7), tree186),
    ((3, 6, 9), tree187),
    ((3, 6, 10), tree188),
    ((3, 6, 12), tree189),
    ((3, 6, 13), tree190),
    ((3, 7, 8), tree191),
    ((3, 7, 11), tree192),
    ((3, 7, 14), tree193),
    ((3, 8, 9), tree194),
    ((3, 8, 10), tree195),
    ((3, 8, 12), tree196),
    ((3, 8, 13), tree197),
    ((3, 9, 11), tree198)]

theorem chunk4_ok : ∀ p ∈ chunk4,
    checkTree (spec false p.1.1 p.1.2.1 p.1.2.2) [] p.2 = true := by
  intro p hp
  simp only [chunk4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
  exacts [tree152_ok, tree153_ok, tree154_ok, tree155_ok, tree156_ok, tree157_ok, tree158_ok,
      tree159_ok, tree160_ok, tree161_ok, tree162_ok, tree163_ok, tree164_ok, tree165_ok,
      tree166_ok, tree167_ok, tree168_ok, tree169_ok, tree170_ok, tree171_ok, tree172_ok,
      tree173_ok, tree174_ok, tree175_ok, tree176_ok, tree177_ok, tree178_ok, tree179_ok,
      tree180_ok, tree181_ok, tree182_ok, tree183_ok, tree184_ok, tree185_ok, tree186_ok,
      tree187_ok, tree188_ok, tree189_ok, tree190_ok, tree191_ok, tree192_ok, tree193_ok,
      tree194_ok, tree195_ok, tree196_ok, tree197_ok, tree198_ok]

end Heilbronn.Nine.C1OneLowerHex.TreesTopCap
