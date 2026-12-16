/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.SixBoundary.RadialCover

/-! # The certificate model of the side-opposite cover

The side-opposite certificates in the generic form `Heilbronn.Nine.SixRadial` (generated from the
certificate data):

* points `0, …, 8` are `A, B, C, X, D, Y, F, H, Q` (the hull octagon and `Q`); variables
  `0, …, 11` are `a, h, b, c, d, f, x, y, z, w, r, t`;
* `factors`: the 32 affine factors; `base`: the 56 hull triangles and the four tests
  `[CDQ] > 0`, `[DFQ] > 0`, `[BXQ] > 0`, `[BHQ] < 0` (`r₂, r₄ ≥ 2`, `2 ≤ r₁ ≤ 5`);
  `extra`: the ten costs (`W`, `hc` by the side of `HC`, the empty `ABH`, `BCX`, the ears);
* `Heilbronn.Nine.SixBoundary.SideOppositeEnum`: the enumeration of the 97 radial words of `Q`;
* the certificates (one per theorem) are in `Heilbronn.Nine.SixBoundary.SideOppositeTrees*`.
-/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySideOpposite.Model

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

/-- The 32 affine factors. -/
def factors : List Expr :=
  [v 0 - k (1 / 7),
    v 2 - k (1 / 8),
    v 1 - k (1 / 2),
    v 3 - k (32 / 73),
    v 4 - k (1 / 2),
    1 - v 1,
    k (65 / 73) - v 3,
    k (65 / 73) - v 4,
    k (65 / 73) - v 5,
    v 4 - v 0,
    v 1 - v 4,
    v 5 - v 2,
    v 3 - v 5,
    v 1 - v 0 - k (8 / 73),
    v 3 - v 2 - k (8 / 73),
    1 - v 6,
    v 6 - v 3 - k (8 / 73),
    v 7 - k (1 / 7),
    v 4 - v 7 - k (7 / 36),
    1 - v 8,
    1 - v 9,
    v 8 - v 5 - k (8 / 73),
    v 9 - v 4 - k (8 / 73),
    v 10 - k (8 / 73),
    k (65 / 73) - v 10,
    v 11 - k (8 / 73),
    k (65 / 73) - v 11,
    v 10 - k (1 / 8),
    v 11 - k (1 / 7),
    v 8 - v 5 - k (16 / 73),
    v 9 - v 4 - k (1 / 8),
    k (29 / 64) - v 2]

/-- The hull triangles (positive) and the four tests of `Q`. -/
def base : List SFact :=
  (lexTriples 8).map (fun t => (t, true)) ++
    [((2, 4, 8), true), ((4, 6, 8), true), ((1, 3, 8), true), ((1, 7, 8), false)]

/-- The occupancy bounds `σ`, `3σ`. -/
def bnd (m : ℕ) : ℚ := if m = 0 then 8 / 73 else 24 / 73

/-- `W = [HCDF] = 1 - (h-d)(c-f)`. -/
def eW : Expr := 1 - (v 1 - v 4) * (v 3 - v 5)

/-- `hc`. -/
def eHC : Expr := v 1 * v 3

/-- The doubled area of the triangle `t`. -/
def tri (t : ℕ × ℕ × ℕ) : Expr := esarea (pt t.1) (pt t.2.1) (pt t.2.2)

/-- The ten costs: `W - 4σ | 2σ`, `hc - 4σ | 7/11` (by the sign of `[CHQ]`), `3σ - [ABH]`,
`3σ - [BCX]`, `13/16 - [ear]`. -/
def extra (tb : List SFact) : List Expr :=
  (match lookup tb (2, 7, 8) with
    | some false => [eW - k (32 / 73), eHC - k (32 / 73)]
    | some true => [eW - k (16 / 73), eHC - k (7 / 11)]
    | none => [k 0, k 0]) ++
  [k (24 / 73) - tri (0, 1, 7), k (24 / 73) - tri (1, 2, 3)] ++
  [(0, 1, 7), (0, 1, 2), (1, 2, 4), (2, 4, 6), (4, 6, 7), (0, 6, 7)].map fun t => k (13 / 16) -
      tri t

/-- The package. -/
def pkg : Pkg := ⟨8, 9, pt, factors, base, bnd, [8], extra⟩

/-- The 97 words of `Q`, in lexicographic order. -/
def words : List (List ℕ) :=
  [[1, 2, 6, 5, 5, 4, 3, 2],
    [1, 3, 6, 5, 4, 4, 3, 2],
    [1, 4, 6, 5, 4, 3, 3, 2],
    [1, 5, 6, 5, 4, 3, 2, 2],
    [2, 2, 2, 5, 5, 5, 4, 3],
    [2, 2, 3, 5, 5, 4, 4, 3],
    [2, 2, 4, 5, 5, 4, 3, 3],
    [2, 2, 5, 5, 5, 4, 3, 2],
    [2, 3, 2, 5, 4, 5, 4, 3],
    [2, 3, 3, 5, 4, 4, 4, 3],
    [2, 3, 4, 5, 4, 4, 3, 3],
    [2, 3, 5, 5, 4, 4, 3, 2],
    [2, 4, 3, 5, 4, 3, 4, 3],
    [2, 4, 4, 5, 4, 3, 3, 3],
    [2, 4, 5, 5, 4, 3, 3, 2],
    [2, 5, 4, 5, 4, 3, 2, 3],
    [2, 5, 5, 5, 4, 3, 2, 2],
    [3, 2, 2, 1, 5, 6, 5, 4],
    [3, 2, 2, 2, 5, 5, 5, 4],
    [3, 2, 2, 3, 5, 5, 4, 4],
    [3, 2, 2, 4, 5, 5, 4, 3],
    [3, 2, 3, 2, 5, 4, 5, 4],
    [3, 2, 3, 3, 5, 4, 4, 4],
    [3, 2, 3, 4, 5, 4, 4, 3],
    [3, 2, 4, 3, 5, 4, 3, 4],
    [3, 2, 4, 4, 5, 4, 3, 3],
    [3, 2, 5, 4, 5, 4, 3, 2],
    [3, 3, 2, 1, 4, 6, 5, 4],
    [3, 3, 2, 2, 4, 5, 5, 4],
    [3, 3, 2, 3, 4, 5, 4, 4],
    [3, 3, 2, 4, 4, 5, 4, 3],
    [3, 3, 3, 2, 4, 4, 5, 4],
    [3, 3, 3, 3, 4, 4, 4, 4],
    [3, 3, 3, 4, 4, 4, 4, 3],
    [3, 3, 4, 3, 4, 4, 3, 4],
    [3, 3, 4, 4, 4, 4, 3, 3],
    [3, 3, 5, 4, 4, 4, 3, 2],
    [3, 4, 3, 2, 4, 3, 5, 4],
    [3, 4, 3, 3, 4, 3, 4, 4],
    [3, 4, 3, 4, 4, 3, 4, 3],
    [3, 4, 4, 3, 4, 3, 3, 4],
    [3, 4, 4, 4, 4, 3, 3, 3],
    [3, 4, 5, 4, 4, 3, 3, 2],
    [3, 5, 4, 3, 4, 3, 2, 4],
    [3, 5, 4, 4, 4, 3, 2, 3],
    [3, 5, 5, 4, 4, 3, 2, 2],
    [4, 3, 2, 1, 2, 6, 5, 5],
    [4, 3, 2, 1, 3, 6, 5, 4],
    [4, 3, 2, 2, 2, 5, 5, 5],
    [4, 3, 2, 2, 3, 5, 5, 4],
    [4, 3, 2, 3, 2, 5, 4, 5],
    [4, 3, 2, 3, 3, 5, 4, 4],
    [4, 3, 2, 4, 3, 5, 4, 3],
    [4, 3, 3, 2, 2, 4, 5, 5],
    [4, 3, 3, 2, 3, 4, 5, 4],
    [4, 3, 3, 3, 2, 4, 4, 5],
    [4, 3, 3, 3, 3, 4, 4, 4],
    [4, 3, 3, 4, 3, 4, 4, 3],
    [4, 3, 4, 3, 2, 4, 3, 5],
    [4, 3, 4, 3, 3, 4, 3, 4],
    [4, 3, 4, 4, 3, 4, 3, 3],
    [4, 3, 5, 4, 3, 4, 3, 2],
    [4, 4, 3, 2, 2, 3, 5, 5],
    [4, 4, 3, 2, 3, 3, 5, 4],
    [4, 4, 3, 3, 2, 3, 4, 5],
    [4, 4, 3, 3, 3, 3, 4, 4],
    [4, 4, 3, 4, 3, 3, 4, 3],
    [4, 4, 4, 3, 2, 3, 3, 5],
    [4, 4, 4, 3, 3, 3, 3, 4],
    [4, 4, 4, 4, 3, 3, 3, 3],
    [4, 4, 5, 4, 3, 3, 3, 2],
    [4, 5, 4, 3, 2, 3, 2, 5],
    [4, 5, 4, 3, 3, 3, 2, 4],
    [4, 5, 4, 4, 3, 3, 2, 3],
    [4, 5, 5, 4, 3, 3, 2, 2],
    [5, 4, 3, 2, 2, 1, 5, 6],
    [5, 4, 3, 2, 2, 2, 5, 5],
    [5, 4, 3, 2, 3, 2, 5, 4],
    [5, 4, 3, 3, 2, 1, 4, 6],
    [5, 4, 3, 3, 2, 2, 4, 5],
    [5, 4, 3, 3, 3, 2, 4, 4],
    [5, 4, 3, 4, 3, 2, 4, 3],
    [5, 4, 4, 3, 2, 1, 3, 6],
    [5, 4, 4, 3, 2, 2, 3, 5],
    [5, 4, 4, 3, 3, 2, 3, 4],
    [5, 4, 4, 4, 3, 2, 3, 3],
    [5, 4, 5, 4, 3, 2, 3, 2],
    [5, 5, 4, 3, 2, 1, 2, 6],
    [5, 5, 4, 3, 2, 2, 2, 5],
    [5, 5, 4, 3, 3, 2, 2, 4],
    [5, 5, 4, 4, 3, 2, 2, 3],
    [5, 5, 5, 4, 3, 2, 2, 2],
    [6, 5, 4, 3, 2, 1, 1, 6],
    [6, 5, 4, 3, 2, 2, 1, 5],
    [6, 5, 4, 3, 3, 2, 1, 4],
    [6, 5, 4, 4, 3, 2, 1, 3],
    [6, 5, 5, 4, 3, 2, 1, 2]]

/-- The initial facts of the word `words[i]`. -/
def leafFacts (i : ℕ) : List SignOrCut := (wordFacts 8 8 (words.getD i [])).map Sum.inl

/-- The excluded branches of word 23: `x ≤ z`, `w ≤ h`, `h-a ≤ 11/20`, `h-a ≥ 2/3`,
`z-f ≤ 11/20`, `f ≥ 1/4`, `c ≤ 2/3` (as nonnegative expressions). -/
def res23 : List Expr :=
  [v 8 - v 6, v 1 - v 9, k (11 / 20) - (v 1 - v 0), v 1 - v 0 - k (2 / 3), k (11 / 20) - (v 8 - v
      5),
    v 5 - k (1 / 4), k (2 / 3) - v 3]

/-- The excluded branches of word 54: `x ≤ z`, `w ≤ h`. -/
def res54 : List Expr := [v 8 - v 6, v 1 - v 9]

end Heilbronn.Nine.SixBoundarySideOpposite.Model
