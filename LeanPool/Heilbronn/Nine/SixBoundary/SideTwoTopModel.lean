/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block17
public import LeanPool.Heilbronn.Nine.CertificateData.Block18

public import LeanPool.Heilbronn.Nine.SixBoundary.RadialCover
public import LeanPool.Heilbronn.Common.DataReader

/-! # The certificate model of the side-two-top cover

The side-two-top certificates in the generic form `Heilbronn.Nine.SixRadial` (generated from the
certificate data):

* points `0, …, 8` are `A, B, C, X, D, E, F, H, O` (the hull octagon and the inner cap point);
  variables `0, …, 11` are `a, h, b, c, d, f, x, y, e_x, e_y, o_x, o_y`;
* `factors`: the 27 affine factors; `base`: the 56 hull triangles and `[DFO] < 0`;
  `extra`: the cost `δ - 3s`;
* `enumTree`: the radial words of `O` (split on its entries, leaves closed by the six words);
* `tree i`: the certificate of the word `words[i]` (kernel-checked, one per theorem).
-/

@[expose] public section

noncomputable section

namespace Heilbronn.Nine.SixBoundarySideTwoTop.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- The nine points as expressions. -/
def pt : ℕ → Expr × Expr
  | 0 => (0, v 0)
  | 1 => (v 2, 0)
  | 2 => (v 3, 0)
  | 3 => (v 6, v 7)
  | 4 => (1, v 4)
  | 5 => (v 8, v 9)
  | 6 => (v 5, 1)
  | 7 => (0, v 1)
  | 8 => (v 10, v 11)
  | _ => (0, 0)

/-- The 27 affine factors. -/
def factors : List Expr :=
  [v 0 - k (1 / 7),
    v 2 - k (1 / 8),
    v 1 - k (1 / 2),
    v 3 - k (32 / 73),
    1 - v 1,
    k (65 / 73) - v 3,
    v 4 - v 0,
    v 1 - v 4,
    v 5 - v 2,
    v 3 - v 5,
    v 4 - k (1 / 2),
    k (5 / 8) - v 4,
    v 1 - v 0 - k (8 / 73),
    v 3 - v 2 - k (8 / 73),
    v 6 - v 3 - k (8 / 73),
    1 - v 6,
    v 7 - k (1 / 7),
    v 4 - v 7 - k (7 / 36),
    k (25 / 73) - v 5,
    v 8 - v 5 - k (48 / 73),
    v 9 - v 4 - k (24 / 73),
    1 - v 8,
    1 - v 9,
    v 10 - v 5 - k (16 / 73),
    v 11 - v 4 - k (1 / 8),
    k (65 / 73) - v 10,
    k (65 / 73) - v 11]

/-- The hull triangles (positive) and `[DFO] < 0`. -/
def base : List SFact := (lexTriples 8).map (fun t => (t, true)) ++ [((4, 6, 8), false)]

/-- The occupancy bounds `s`, `3s`. -/
def bnd (m : ℕ) : ℚ := if m = 0 then 8 / 73 else 24 / 73

/-- The cost `δ - 3s`. -/
def extra (_ : List SFact) : List Expr := [(1 - v 4) * (1 - v 5) - k (24 / 73)]

/-- The package. -/
def pkg : Pkg := ⟨8, 9, pt, factors, base, bnd, [8], extra⟩

/-- The six possible words of `O`. -/
def words : List (List ℕ) :=
  [[4, 3, 2, 1, 1, 6, 6, 5],
    [4, 3, 2, 2, 1, 5, 6, 5],
    [4, 3, 3, 2, 1, 4, 6, 5],
    [4, 4, 3, 2, 1, 3, 6, 5],
    [5, 4, 3, 2, 1, 1, 6, 6],
    [5, 4, 3, 2, 1, 2, 6, 5]]

/-- The enumeration of the words of `O`. -/
def enumTree : Cover.Tree Split :=
  .node (.vertex 8 4) [.node (.vertex 8 6) [.node (.vertex 8 0) [.node (.vertex 8 1) [.node
    (.vertex 8 5) [.node (.vertex 8 2) [.node (.vertex 8 3) [.node (.vertex 8 7) [.closed 2]]],
    .node (.vertex 8 2) [.node (.vertex 8 3) [.node (.vertex 8 7) [.closed 1]]], .node (.vertex 8
    2) [.node (.vertex 8 3) [.node (.vertex 8 7) [.closed 0]]]], .node (.vertex 8 5) [.node
    (.vertex 8 2) [.node (.vertex 8 3) [.node (.vertex 8 7) [.closed 3]]]]], .node (.vertex 8 1)
    [.node (.vertex 8 5) [], .node (.vertex 8 5) [.node (.vertex 8 2) [.node (.vertex 8 3) [.node
    (.vertex 8 7) [.closed 4]]], .node (.vertex 8 2) [.node (.vertex 8 3) [.node (.vertex 8 7)
    [.closed 5]]]]]]]]

theorem enum_ok : checkTree (pkg.spec (pkg.enumClosed 8 words)) [] enumTree = true := by
  tree_decide

/-- The initial facts of the word `words[i]`. -/
def leafFacts (i : ℕ) : List SignOrCut := (wordFacts 8 8 (words.getD i [])).map Sum.inl

/-- The certificate of the word `[4, 3, 2, 1, 1, 6, 6, 5]` (46 terms). -/
noncomputable def tree0 : Cover.Tree Split :=
  .cert (certificate3075)

theorem ok0 : checkTree (pkg.spec Pkg.noClosed) (leafFacts 0) tree0 = true := by
  tree_decide

/-- The certificate of the word `[4, 3, 2, 2, 1, 5, 6, 5]` (50 terms). -/
noncomputable def tree1 : Cover.Tree Split :=
  .cert (certificate3076)

theorem ok1 : checkTree (pkg.spec Pkg.noClosed) (leafFacts 1) tree1 = true := by
  tree_decide

/-- The certificate of the word `[4, 3, 3, 2, 1, 4, 6, 5]` (86 terms). -/
noncomputable def tree2 : Cover.Tree Split :=
  .cert (certificate3077)

theorem ok2 : checkTree (pkg.spec Pkg.noClosed) (leafFacts 2) tree2 = true := by
  tree_decide

/-- The certificate of the word `[4, 4, 3, 2, 1, 3, 6, 5]` (89 terms). -/
noncomputable def tree3 : Cover.Tree Split :=
  .cert (certificate3078)

theorem ok3 : checkTree (pkg.spec Pkg.noClosed) (leafFacts 3) tree3 = true := by
  tree_decide

/-- The certificate of the word `[5, 4, 3, 2, 1, 1, 6, 6]` (58 terms). -/
noncomputable def tree4 : Cover.Tree Split :=
  .cert (certificate3079)

theorem ok4 : checkTree (pkg.spec Pkg.noClosed) (leafFacts 4) tree4 = true := by
  tree_decide

/-- The certificate of the word `[5, 4, 3, 2, 1, 2, 6, 5]` (186 terms). -/
noncomputable def tree5 : Cover.Tree Split :=
  .cert (certificate3080)

theorem ok5 : checkTree (pkg.spec Pkg.noClosed) (leafFacts 5) tree5 = true := by
  tree_decide

theorem all_ok (i : ℕ) (hi : i < 6) :
    ∃ T, checkTree (pkg.spec Pkg.noClosed) (leafFacts i) T = true := by
  interval_cases i
  · exact ⟨_, ok0⟩
  · exact ⟨_, ok1⟩
  · exact ⟨_, ok2⟩
  · exact ⟨_, ok3⟩
  · exact ⟨_, ok4⟩
  · exact ⟨_, ok5⟩

end Heilbronn.Nine.SixBoundarySideTwoTop.Model
