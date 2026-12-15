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

/-! # The top cap certificates, chunk 5

Kernel checks of 3 cases (192 terms), one theorem per case. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerHex.TreesTopCap

open Heilbronn.CertificateData

open Cover C1OneLowerHex.Model

/-- The tree of the case [3, 9, 14]. -/
noncomputable def tree199 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate762)

theorem tree199_ok : checkTree (spec false 3 9 14) [] tree199 = true := by
  tree_decide

/-- The tree of the case [3, 11, 12]. -/
noncomputable def tree200 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate763)

theorem tree200_ok : checkTree (spec false 3 11 12) [] tree200 = true := by
  tree_decide

/-- The tree of the case [3, 12, 14]. -/
noncomputable def tree201 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate764)

theorem tree201_ok : checkTree (spec false 3 12 14) [] tree201 = true := by
  tree_decide

/-- The cases of chunk 5. -/
noncomputable def chunk5 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((3, 9, 14), tree199),
    ((3, 11, 12), tree200),
    ((3, 12, 14), tree201)]

theorem chunk5_ok : ∀ p ∈ chunk5,
    checkTree (spec false p.1.1 p.1.2.1 p.1.2.2) [] p.2 = true := by
  intro p hp
  simp only [chunk5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  exacts [tree199_ok, tree200_ok, tree201_ok]

end Heilbronn.Nine.C1OneLowerHex.TreesTopCap
