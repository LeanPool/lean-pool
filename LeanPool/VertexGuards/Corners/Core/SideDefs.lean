/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.FlagB
public import LeanPool.VertexGuards.Corners.Core.Mirror

/-! # Fragments: the definitions

A *side* `X` of a smallest counterexample is a fragment in the sense of Section 6:
a set of triangles without the root and with exactly two links to the rest, `x : p → x'` and
`y : y' → p`. (Both sides belong to triangles of `X`.) Its center is `p = S.org x`. The kind `Gate`
says what lies behind `y`; the weights are those of Table 2, where `val6` is
`6 (w - 1)`:

| fragment | in | second link `y` | kind | `val6` mod 18 (inner, outer) |
|---|---|---|---|---|
| `M_j`, `Q` | `S` | leads to a plain triangle with apex `p` | `wall` | 0, 6 |
| `A` | `S`, reflex pair `c` of `S` | `lk (pv (nb c)) : a → p` | `jout c` | 0, 6 |
| `Z` | `S.mir`, reflex pair `c` of `S` | in `S.mir`: `pv (nb c) : a → p` | `jin c` | 6, 12 |

As `x` starts at `p` and `y` ends there, the set `Z` of a pair of `S` is a side of the mirror image
`S.mir`. So for a side of `S` of the kind `jin c`, the pair is one of `S.mir`.

The definition also admits a set `X` such that the rest of `S` is a single plain triangle with apex
`p`. In the paper this is not a fragment; here it is excluded later. -/

@[expose] public section

noncomputable section

namespace VertexGuards

/-- What lies behind the second link `y`: a plain triangle with apex `p`; or the junction `J` of a
reflex pair `c`, which lies outside `X` (then `X` is an `A`); or `J` and `t` lie in `X`, and `y` is
a side of `J` (then `X` is a `Z`). -/
inductive Gate (D : Type) : Type
  | wall : Gate D
  | jout (c : D) : Gate D
  | jin (c : D) : Gate D

/-- 1 for a `Z`, otherwise 0 -/
def Gate.jins {D : Type} : Gate D → ℕ
  | .wall => 0
  | .jout _ => 0
  | .jin _ => 1

@[simp] theorem Gate.jins_wall {D : Type} : (Gate.wall : Gate D).jins = 0 := rfl
@[simp] theorem Gate.jins_jout {D : Type} (c : D) : (Gate.jout c).jins = 0 := rfl
@[simp] theorem Gate.jins_jin {D : Type} (c : D) : (Gate.jin c).jins = 1 := rfl

namespace Reg

variable {D V : Type} [DecidableEq D]

/-- `X` is inner at `u`: no wall of `S` in `X` starts or ends at `u` -/
def Inn (S : Reg D V) (X : Finset D) (u : V) : Prop :=
  ∀ q ∈ X, S.Wall q → S.org q ≠ u ∧ S.dst q ≠ u

/-- what lies behind the second link `y : y' → p`, for each of the three kinds -/
def Behind (S : Reg D V) (d : D) (X : Finset D) (y : D) : Gate D → Prop
  | .wall => S.WT (S.nx (S.lk y))
  | .jout c => S.DFlag d c ∧ c ∉ X ∧ y = S.lk (S.pv (S.nb c))
  | .jin c => S.mir.DFlag d c ∧ c ∈ X ∧ y = S.nx (S.lk (S.nx c))

/-- **A fragment** `X`. `x : p → x'` and `y : y' → p` are its two links to the rest; the center is
`p = S.org x`. -/
structure Side (S : Reg D V) (d : D) (X : Finset D) (x y : D) (κ : Gate D) : Prop where
  ts : S.TSet X
  nd : d ∉ X
  ex : S.exits X = {x, y}
  ne : x ≠ y
  at_p : S.dst y = S.org x
  /-- no triangle of `X` is plain with apex `p` -/
  quiet : ∀ q ∈ X, S.Post q → S.org (S.pv q) ≠ S.org x
  /-- the triangle behind `x` is plain with apex `p` -/
  gx : S.WT (S.pv (S.lk x))
  gy : S.Behind d X y κ
  /-- the weight of an inner fragment: 1 modulo 3, for a `Z` 2 -/
  vi : S.Inn X (S.org x) → (S.res X).val6 % 18 = 6 * κ.jins
  /-- the weight of an outer fragment: 2 modulo 3, for a `Z` 0 -/
  vo : ¬ S.Inn X (S.org x) → (S.res X).val6 % 18 = 6 + 6 * κ.jins

/-- **The smallest fragment `X`** in the text after Proposition 6.2. It is not
trivial, that is, not a single triangle (three sides). Every fragment with fewer triangles is
trivial, in all complexes that are reached from `S` or from its mirror image. -/
structure MinSide (r : Rule V) (S : Reg D V) (d : D) (X : Finset D) (x y : D) (κ : Gate D) :
    Prop where
  side : S.Side d X x y κ
  big : X.card ≠ 3
  least : ∀ (T : Reg D V) (X' : Finset D) (x' y' : D) (κ' : Gate D),
    Reach r d S T ∨ Reach r.mir d S.mir T → T.Side d X' x' y' κ' → X'.card < X.card → X'.card = 3

/-- A regular vertex of `X`: not `p`, and if `X` is a `Z`, not `a` (there `y : a → p`). -/
def Regular (S : Reg D V) (X : Finset D) (x y : D) (κ : Gate D) (u : V) : Prop :=
  (∃ q ∈ X, S.org q = u) ∧ u ≠ S.org x ∧ (κ.jins = 1 → u ≠ S.org y)

/-- the wall `q` is loaded, and its triangle is a trivial fragment `M_j`: it lies between two plain
triangles whose apex is the vertex opposite `q` -/
def CapWish (S : Reg D V) (q : D) : Prop :=
  0 < S.dm q ∧ S.WT (S.nx (S.lk (S.nx q))) ∧ S.WT (S.pv (S.lk (S.pv q)))

/-- an exceptional wall: loaded, but its triangle is no trivial fragment `M_j` -/
def FreeWish (S : Reg D V) (q : D) : Prop := 0 < S.dm q ∧ ¬ S.CapWish q

/-- an exceptional vertex `u` of `X`: regular, the apex of no plain triangle, and no loaded wall
ends at it; this means `v(u) = 0` -/
def FreeCorner (S : Reg D V) (X : Finset D) (x y : D) (κ : Gate D) (u : V) : Prop :=
  S.Regular X x y κ u ∧ S.v0 u = 0 ∧ S.Bare u

open Classical in
/-- the number of vertices of `X` that come from `p`: one if `X` is inner, two if it is outer -/
def copies (S : Reg D V) (X : Finset D) (p : V) : ℕ := if S.Inn X p then 1 else 2

open Classical in
/-- the number of exceptional walls of `X` -/
def fw (S : Reg D V) (X : Finset D) : ℕ := (X.filter fun q => S.FreeWish q).card

open Classical in
/-- the number of exceptional vertices of `X` -/
def fc (S : Reg D V) (X : Finset D) (x y : D) (κ : Gate D) : ℕ :=
  ((X.image S.org).filter fun u => S.FreeCorner X x y κ u).card

/-- Lemma 6.7, case (β), for the critical pair `c`: the triangle `(p, a, u)` behind
`p a` has the loaded wall `a u`, and the triangle behind `p u` is plain with apex `p`. -/
def FrontBeside (S : Reg D V) (c : D) : Prop :=
  0 < S.dm (S.pv (S.lk (S.pv (S.nb c)))) ∧
    S.WT (S.pv (S.lk (S.nx (S.lk (S.pv (S.nb c))))))

end Reg
end VertexGuards
