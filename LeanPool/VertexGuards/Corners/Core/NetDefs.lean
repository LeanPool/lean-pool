/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Side

/-! # Charges: the definitions

Section 7.1 of the paper. Let `X` be a set of whole triangles of `S`, and `v` a vertex of
`X`. The *charge* of `v` is `net X v = 2 * copies - U - E + Db`. Here
* `copies`, written `(S.res X).cop v`, is the number of vertices of `X` that come from the vertex
`v` of `S`,
  one for each stretch of its fan in `X`. The paper gives each of them a charge of its own, and
  `net` is their
  sum;
* `U` is ρ(v), the number of pairs of a plain triangle in `X` and a link of it that is inside `X`
and reflex
  at `v`;
* `E` is ℓ(v), the number of loaded walls of `X` that end at `v`;
* `Db` is r(v), the number of pairs of a reflex plain triangle with the apex `v`, both neighbors
in `X`, and
  one of these neighbors that is plain.

`phi`, `lam`, `DD` are φ(X), λ(X), r(X) in the paper. A pair of a triangle and one of its sides is
the same as
a dart, so all these are numbers of darts.

`Min.net_nonneg`, `Min.net_sum`, `Min.net_convex` hold for every set `X` of whole triangles, so
for a fragment
and for all of `S`. A critical pair `(t, J)` is given by the wall `c` of `t`: `FFlag` is a
flippable pair and
`DFlag` a reflex pair, with `J` behind the side `pv c` of `t`. The pairs with `J` behind `nx c`
are those of
the mirror image `S.mir`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

/-! ## 1. The definitions -/
section Words
variable {D V : Type} [DecidableEq D]

open Classical in
/-- the vertices of `X` -/
def nms (S : Reg D V) (X : Finset D) : Finset V := X.image S.org

omit [DecidableEq D] in
theorem mem_nms {S : Reg D V} {X : Finset D} {v : V} : v ∈ S.nms X ↔ ∃ z ∈ X, S.org z = v := by
  classical
  unfold nms
  rw [Finset.mem_image]

open Classical in
/-- ρ(v): pairs of a plain triangle in `X` and one of its links that is inside `X` and reflex at
`v` -/
def U (S : Reg D V) (X : Finset D) (v : V) : ℕ :=
  (X.filter fun y => S.HasWT y ∧ S.lk y ∈ X ∧
    ((S.Mk y ∧ S.org y = v) ∨ (S.Mk (S.lk y) ∧ S.dst y = v))).card

open Classical in
/-- ℓ(v): the loaded walls of `X` with the end `v` -/
def E (S : Reg D V) (X : Finset D) (v : V) : ℕ :=
  (X.filter fun q => 0 < S.dm q ∧ (S.org q = v ∨ S.dst q = v)).card

/-- `c` is the wall of a reflex plain triangle, and both neighbors of this triangle lie in `X` -/
def Dou (S : Reg D V) (X : Finset D) (c : D) : Prop :=
  S.WT c ∧ S.Mk (S.pv c) ∧ S.Mk (S.ob c) ∧ S.nb c ∈ X ∧ S.ob c ∈ X

open Classical in
/-- r(v): pairs of a reflex plain triangle with the apex `v`, both neighbors in `X`, and a plain
neighbor of
it -/
def Db (S : Reg D V) (X : Finset D) (v : V) : ℕ :=
  (X.filter fun c => S.Dou X c ∧ S.apex c = v ∧ S.HasWT (S.nb c)).card +
    (X.filter fun c => S.Dou X c ∧ S.apex c = v ∧ S.HasWT (S.ob c)).card

/-- **the charge of the vertex `v` of `S` in `X`**; if `X` has two vertices at `v`, the sum of their
charges -/
def net (S : Reg D V) (X : Finset D) (v : V) : ℤ :=
  2 * ((S.res X).cop v : ℤ) - S.U X v - S.E X v + S.Db X v

open Classical in
/-- φ(X): pairs of a plain triangle in `X` and one of its links that is inside `X` and flippable -/
def phi (S : Reg D V) (X : Finset D) : ℕ :=
  (X.filter fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Flp y).card

open Classical in
/-- λ(X): pairs of a plain triangle in `X` and one of its links that leads out of `X` -/
def lam (S : Reg D V) (X : Finset D) : ℕ :=
  (X.filter fun y => S.HasWT y ∧ S.Link y ∧ S.lk y ∉ X).card

open Classical in
/-- r(X): all pairs that are counted in `Db` -/
def DD (S : Reg D V) (X : Finset D) : ℕ :=
  (X.filter fun c => S.Dou X c ∧ S.HasWT (S.nb c)).card +
    (X.filter fun c => S.Dou X c ∧ S.HasWT (S.ob c)).card

open Classical in
/-- the flippable pairs in `X`, with `J` behind the side `pv c` of `t` -/
def cntF (S : Reg D V) (d : D) (X : Finset D) : Finset D :=
  X.filter fun c => S.FFlag d c ∧ S.nb c ∈ X

open Classical in
/-- the counted reflex pairs in `X`, with `J` behind the side `pv c` of `t`: the other neighbor of
`t` lies in
`X` and is plain -/
def cntD (S : Reg D V) (d : D) (X : Finset D) : Finset D :=
  X.filter fun c => S.DFlag d c ∧ S.nb c ∈ X ∧ S.ob c ∈ X ∧ S.HasWT (S.ob c)

/-- The reflex pair in case (iii) of Lemma 7.4: `c` is the wall of a triangle `t` in `X`, `(t, J)`
is a reflex pair, where `J` may lie outside `X`, and the other neighbor of `t` lies in `X` and is
loaded. So
the pair is not counted. Both the wall `c` and the loaded wall end at `v` -/
def Unc (S : Reg D V) (d : D) (X : Finset D) (v : V) : Prop :=
  ∃ c ∈ X, S.DFlag d c ∧ S.ob c ∈ X ∧ S.Wall (S.nx (S.ob c)) ∧ 0 < S.dm (S.nx (S.ob c)) ∧
    S.dst c = v

/-- **A charge of 2 for a convex vertex `v`** (Lemma 7.4 and Corollary 7.5): a set `A` of
vertices of `X` that contains `v` and has together a charge of at least 2. There are three kinds:
* `A` is `v` alone, and `v` is no end of a loaded wall;
* `v` is an end of the wall `q` of a trivial fragment of a hub, and `A` consists of ends of `q`;
* `v` is such an end, `A` consists of `v` and the hub `apex q`, and the link between them is the
only link
  that is reflex at the hub. -/
structure Pay (S : Reg D V) (X : Finset D) (v : V) (A : Finset V) : Prop where
  sub : A ⊆ S.nms X
  mem : v ∈ A
  two : 2 ≤ ∑ u ∈ A, S.net X u
  who : ((∀ u ∈ A, u = v) ∧ ∀ q ∈ X, 0 < S.dm q → S.org q ≠ v ∧ S.dst q ≠ v) ∨
    (∃ q ∈ X, S.CapWish q ∧ (S.org q = v ∨ S.dst q = v) ∧ ∀ u ∈ A, u = S.org q ∨ u = S.dst q) ∨
    ∃ q ∈ X, S.CapWish q ∧ (∀ u ∈ A, u = v ∨ u = S.apex q) ∧
      ((S.org q = v ∧ S.Mk (S.pv q) ∧ ∀ s, S.Mk s → S.org s = S.apex q → s = S.pv q) ∨
        (S.dst q = v ∧ S.Mk (S.lk (S.nx q)) ∧
          ∀ s, S.Mk s → S.org s = S.apex q → s = S.lk (S.nx q)))

end Words

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c s s' x y : D} {k : ℕ}
  {X : Finset D} {p v w : V} {j : ℕ} {A B : Finset V}

/-! ## 2. The vertices in the mirror image -/

theorem mir_nms (h : S.Glued) (hX : S.TSet X) : S.mir.nms X = S.nms X := by
  ext v
  rw [mem_nms, mem_nms]
  exact mir_name h hX

end Reg
end VertexGuards
