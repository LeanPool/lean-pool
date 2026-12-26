/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset

/-! # Complexes, flips, good sets: the definitions

This file defines what is needed to state Theorem 2.8, which is `Reg.Kf` for one
complex and one root. It contains only definitions, `Decidable` instances, and lemmas that unfold a
definition.

A *dart* is one side of one triangle, run through counterclockwise. A *region* `S : Reg D V` is a
finite set `A` of darts with two maps, `nx` (the next side of the same triangle) and `lk` (the side
it is glued to), and with a vertex and an angle for every dart. Two glued sides are two darts `x`,
`lk x`. A side is a *link* if its partner is in `A`, too, and a *wall* otherwise. So a part of `S`
is the same region with fewer darts (`res`); the maps do not change.

Angles are measured in units of 180 degrees. The names in the code are not always the words of the
paper:
* A region in the class `Piece` is a complex (Definition 2.1). Its lines are the
  boundary curves; `ln v` is the number of the curve that contains `v`, and `o` is the number of the
  outer curve. The excess `exc` of a curve is minus its turning.
* Condition (C1) is replaced by an inequality, the field `flat`: links + 2 ≤ triangles + curves.
  Condition (C2) is no field; it follows from the others (`Piece.no_closed_run`).
* `dm` counts the demands on walls and `am` the demands at vertices. With the weight `w` of the
  paper, `val6 = 6 (w - 1)`.
* `Mk` is reflex, `Flp` flippable, `Leans` supported, `Front` loaded, `Free` allowed (for a flip).

A vertex is given by its name in `V`. In a part of `S`, several vertices can have the same name;
`Exact` says that this does not happen. -/

@[expose] public section

noncomputable section

namespace VertexGuards

/-- Triangles glued along sides. Nothing is said about the values of the functions outside `A`. -/
@[ext] structure Reg (D V : Type) where
  /-- the darts in use -/
  A : Finset D
  /-- the next side of the same triangle -/
  nx : D → D
  /-- the side it is glued to -/
  lk : D → D
  /-- the vertex where the dart starts -/
  org : D → V
  /-- the angle of the triangle at this vertex; 1 means 180 degrees -/
  ang : D → ℝ
  /-- the number of demands on a wall: one of its two ends must be a guard. Each adds 1 to the
  weight -/
  dm : D → ℕ
  /-- the number of demands at the start of a wall: this vertex must be a guard. Each adds 2 to the
  weight -/
  am : D → ℕ

/-- The choices in a flip. The link goes from `x` to `y`; the first triangle is `x y z`, with the
angles `x₁`, `y₁` at `x`, `y`; the second is `y x w`, with the angles `x₂`, `y₂` at `x`, `y`. The
paper takes the new angles from a quadrilateral in the plane. Here every choice that keeps all
angles positive is admitted, and the theorem holds for each `Rule`. -/
structure Rule (V : Type) where
  /-- the new angle at `z` in the triangle `x w z` -/
  cut : V → V → V → V → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- does the partner `lk s` (true) or `s` itself (false) become the dart `w → z`? -/
  sw : V → V → V → V → ℝ → ℝ → ℝ → ℝ → Bool
  good : ∀ (x y z w : V) (x₁ y₁ x₂ y₂ : ℝ), 0 < x₁ → 0 < y₁ → 0 < x₂ → 0 < y₂ →
    x₁ + y₁ < 1 → x₂ + y₂ < 1 → x₁ + x₂ < 1 → y₁ + y₂ < 1 →
    0 < cut x y z w x₁ y₁ x₂ y₂ ∧
    cut x y z w x₁ y₁ x₂ y₂ < 1 - x₁ - y₁ ∧
    0 < 1 - (x₁ + x₂) - cut x y z w x₁ y₁ x₂ y₂ ∧
    1 - (x₁ + x₂) - cut x y z w x₁ y₁ x₂ y₂ < 1 - x₂ - y₂

namespace Reg
variable {D V : Type}

/-! ## Definitions that need no `DecidableEq D` -/
section Plain
variable (S : Reg D V)

/-- the side before `x` -/
def pv (x : D) : D := S.nx (S.nx x)
/-- the vertex where `x` ends -/
def dst (x : D) : V := S.org (S.nx x)
/-- the next dart that starts at the same vertex: one step around the vertex, over the side before
`x` -/
def rot (x : D) : D := S.lk (S.pv x)
/-- the dart before it that starts at the same vertex: one step back, over `x` -/
def back (x : D) : D := S.nx (S.lk x)
/-- `x` is a link: it is glued to another side in use -/
def Link (x : D) : Prop := x ∈ S.A ∧ S.lk x ∈ S.A ∧ S.lk x ≠ x
/-- `x` is a wall: a side in use that is not a link -/
def Wall (x : D) : Prop := x ∈ S.A ∧ ¬ S.Link x
/-- `B` consists of whole triangles -/
def TSet (B : Finset D) : Prop := B ⊆ S.A ∧ ∀ x ∈ B, S.nx x ∈ B
/-- whole triangles, and no link leaves `B` -/
def Closed (B : Finset D) : Prop := S.TSet B ∧ ∀ x ∈ B, S.Link x → S.lk x ∈ B
/-- `S` is connected and not empty: only `S` itself is a nonempty closed set -/
def Conn : Prop := S.A.Nonempty ∧ ∀ B : Finset D, S.Closed B → B.Nonempty → B = S.A

/-- the part `B` of `S`: the same functions, fewer darts -/
def res (B : Finset D) : Reg D V := { S with A := B }
/-- more demands: `e` on walls, `a` at vertices -/
def more (e a : D → ℕ) : Reg D V :=
  { S with dm := fun x => S.dm x + e x, am := fun x => S.am x + a x }

/-- the finite laws of a gluing -/
structure Glued : Prop where
  nxA : ∀ x ∈ S.A, S.nx x ∈ S.A
  nx3 : ∀ x ∈ S.A, S.nx (S.nx (S.nx x)) = x
  nx1 : ∀ x ∈ S.A, S.nx x ≠ x
  lk2 : ∀ x ∈ S.A, S.lk (S.lk x) = x
  /-- a glued side runs the other way in the neighbor -/
  ends : ∀ x, S.Link x → S.org (S.lk x) = S.dst x
  /-- demands on sides stand on walls -/
  dmW : ∀ x ∈ S.A, 0 < S.dm x → ¬ S.Link x
  /-- a demand at a vertex is written on a wall that starts there; so no flip moves it -/
  amW : ∀ x ∈ S.A, 0 < S.am x → ¬ S.Link x

/-- At most one wall starts at each vertex, so different vertices have different names. This is
asked only of the smallest counterexample -/
def Exact : Prop := ∀ x y, S.Wall x → S.Wall y → S.org x = S.org y → x = y

/-- the numbers of the boundary curves; `ln v` is the curve that contains the vertex `v` -/
def labels (ln : V → ℕ) : Finset ℕ := S.A.image fun x => ln (S.org x)

open Classical in
/-- the sum of all angles at `v`. Use `tot_eq` if `V` has its own `DecidableEq` -/
def tot (v : V) : ℝ := ∑ x ∈ S.A with S.org x = v, S.ang x

/-- the link `x` is reflex at the vertex where `x` starts: the two angles beside it there have a sum
of at least 180 degrees -/
def Mk (x : D) : Prop := S.Link x ∧ 1 ≤ S.ang x + S.ang (S.nx (S.lk x))
/-- the link is flippable: reflex at neither end -/
def Flp (x : D) : Prop := S.Link x ∧ ¬ S.Mk x ∧ ¬ S.Mk (S.lk x)

/-- the answer of the rule for the link `s`: which dart becomes `w → z` -/
def swb (r : Rule V) (s : D) : Bool :=
  r.sw (S.org s) (S.dst s) (S.org (S.pv s)) (S.org (S.pv (S.lk s)))
    (S.ang s) (S.ang (S.nx s)) (S.ang (S.nx (S.lk s))) (S.ang (S.lk s))
/-- the answer of the rule for the link `s`: the new angle at `z` in the triangle `x w z` -/
def gz (r : Rule V) (s : D) : ℝ :=
  r.cut (S.org s) (S.dst s) (S.org (S.pv s)) (S.org (S.pv (S.lk s)))
    (S.ang s) (S.ang (S.nx s)) (S.ang (S.nx (S.lk s))) (S.ang (S.lk s))
/-- `s₁`, the dart `w → z` after the flip -/
def s1 (r : Rule V) (s : D) : D := if S.swb r s then S.lk s else s
/-- `s₂`, the dart `z → w` after the flip -/
def s2 (r : Rule V) (s : D) : D := if S.swb r s then s else S.lk s

end Plain

/-! ## Definitions that need `DecidableEq D` -/
section Dec
variable [DecidableEq D] (S : Reg D V)

instance decLink (x : D) : Decidable (S.Link x) :=
  inferInstanceAs (Decidable (x ∈ S.A ∧ S.lk x ∈ S.A ∧ S.lk x ≠ x))
instance decWall (x : D) : Decidable (S.Wall x) :=
  inferInstanceAs (Decidable (x ∈ S.A ∧ ¬ S.Link x))
instance decTSet (B : Finset D) : Decidable (S.TSet B) :=
  inferInstanceAs (Decidable (B ⊆ S.A ∧ ∀ x ∈ B, S.nx x ∈ B))
instance decClosed (B : Finset D) : Decidable (S.Closed B) :=
  inferInstanceAs (Decidable (S.TSet B ∧ ∀ x ∈ B, S.Link x → S.lk x ∈ B))

/-- the three sides of the triangle of `x` -/
def tri (x : D) : Finset D := {x, S.nx x, S.pv x}
/-- the walls -/
def W : Finset D := S.A.filter fun x => ¬ S.Link x
/-- the darts of the links (two for each link) -/
def Lks : Finset D := S.A.filter fun x => S.Link x
/-- the darts in `B` whose link leaves `B` -/
def exits (B : Finset D) : Finset D := B.filter fun x => S.Link x ∧ S.lk x ∉ B
/-- `6 (w - 1)` for the weight `w` in equation (2.3). For the triangulation of a polygon
with `n` vertices and `h` holes this is `6 (n + h - 1)` -/
def val6 : ℕ :=
  S.A.card + 3 * S.W.card + 6 * (∑ x ∈ S.A, S.dm x) + 12 * (∑ x ∈ S.A, S.am x)
/-- the gluing at `x` undone: `x` and its partner become walls -/
def unlink (x : D) : Reg D V := { S with lk := fun y => if y = x ∨ y = S.lk x then y else S.lk y }

/-- The excess of the curve `i`: the sum of its angles minus the number of its walls. This is minus
the turning, in units of 180 degrees. A hole of a polygon with `m` vertices has `(m + 2) - m = 2` -/
def exc (ln : V → ℕ) (i : ℕ) : ℝ :=
  ∑ x ∈ S.A with ln (S.org x) = i, (S.ang x - if S.Link x then 0 else 1)

/-- **Complexes** (Definition 2.1): `ln` gives the boundary curves, `o` is the outer
one -/
structure Piece (ln : V → ℕ) (o : ℕ) : Prop extends S.Glued where
  conn : S.Conn
  /-- both ends of a wall lie on the same curve -/
  wall : ∀ x, S.Wall x → ln (S.dst x) = ln (S.org x)
  /-- in place of condition (C1): links + 2 ≤ triangles + curves (with `F` triangles and `L` links,
  `A` has `3 F` darts and `W` has `3 F - 2 L`) -/
  flat : S.A.card + 12 ≤ 6 * (S.labels ln).card + 3 * S.W.card
  pos : ∀ x ∈ S.A, 0 < S.ang x
  sum1 : ∀ x ∈ S.A, S.ang x + S.ang (S.nx x) + S.ang (S.pv x) = 1
  lt2 : ∀ v, S.tot v < 2
  /-- every curve other than the outer one is a hole curve: its turning is at most -360 degrees -/
  hole : ∀ i ∈ S.labels ln, i ≠ o → 2 ≤ S.exc ln i

/-- `S` is a complex, for some numbering of the curves and some outer curve -/
def OK : Prop := ∃ (ln : V → ℕ) (o : ℕ), S.Piece ln o

/-- the triangle of `x` is a leaf: it has at most one link -/
def Leaf (x : D) : Prop := x ∈ S.A ∧ ((S.tri x).filter fun y => S.Link y).card ≤ 1
/-- the triangle of `x` has a wall with a demand -/
def Front (x : D) : Prop := ∃ y ∈ S.tri x, 0 < S.dm y
/-- `G` hits the triangle of `x`: it contains one of its vertices -/
def Hit (G : Finset V) (x : D) : Prop := ∃ y ∈ S.tri x, S.org y ∈ G
/-- `G` supports the triangle of `x`: the triangle behind a flippable link of it is hit (S1), or two
links of it are reflex at their common vertex and the triangles behind both of them are hit (S2) -/
def Leans (G : Finset V) (x : D) : Prop :=
  (∃ y ∈ S.tri x, S.Flp y ∧ S.Hit G (S.lk y)) ∨
  ∃ y ∈ S.tri x, S.Mk y ∧ S.Mk (S.rot y) ∧ S.Hit G (S.lk y) ∧ S.Hit G (S.rot y)
/-- the triangle of `x` is hit or supported by `G`, and hit if it is a leaf; the demands on the side
`x` and at its start are satisfied -/
def Fed (G : Finset V) (x : D) : Prop :=
  (S.Hit G x ∨ S.Leans G x) ∧ (S.Leaf x → S.Hit G x) ∧
  (0 < S.dm x → S.org x ∈ G ∨ S.dst x ∈ G) ∧ (0 < S.am x → S.org x ∈ G)
/-- `G` is good for the root `d` (Definition 2.7) -/
def Good (G : Finset V) (d : D) : Prop := S.Hit G d ∧ ∀ x ∈ S.A, S.Fed G x
/-- the flip of the link `x` is allowed: neither of the two triangles is the root (the triangle of
`d`), has a wall with a demand, or is a leaf -/
def Free (d x : D) : Prop :=
  ∀ y, y = x ∨ y = S.lk x → d ∉ S.tri y ∧ ¬ S.Front y ∧ ¬ S.Leaf y

/-- The link `s : x → y` is flipped. With `t = lk s`, `a = nx s : y → z`, `b = pv s : z → x`,
`c = nx t : x → w`, `e = pv t : w → y` the triangles are `(s, a, b)` and `(t, c, e)` before, and
`(c, s₁, b) = (x, w, z)` and `(a, s₂, e) = (y, z, w)` afterward. -/
protected def flip (r : Rule V) (s : D) : Reg D V :=
  { S with
    nx := fun x =>
      if x = S.nx (S.lk s) then S.s1 r s else
      if x = S.s1 r s then S.pv s else
      if x = S.pv s then S.nx (S.lk s) else
      if x = S.nx s then S.s2 r s else
      if x = S.s2 r s then S.pv (S.lk s) else
      if x = S.pv (S.lk s) then S.nx s else S.nx x
    org := fun x =>
      if x = S.s1 r s then S.org (S.pv (S.lk s)) else
      if x = S.s2 r s then S.org (S.pv s) else S.org x
    ang := fun x =>
      if x = S.nx (S.lk s) then S.ang s + S.ang (S.nx (S.lk s)) else
      if x = S.nx s then S.ang (S.nx s) + S.ang (S.lk s) else
      if x = S.pv s then S.gz r s else
      if x = S.s2 r s then S.ang (S.pv s) - S.gz r s else
      if x = S.s1 r s then 1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s else
      if x = S.pv (S.lk s) then
        S.ang (S.pv (S.lk s)) - (1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s) else
      S.ang x }

instance decLeaf (x : D) : Decidable (S.Leaf x) :=
  inferInstanceAs (Decidable (x ∈ S.A ∧ ((S.tri x).filter fun y => S.Link y).card ≤ 1))
instance decFront (x : D) : Decidable (S.Front x) :=
  inferInstanceAs (Decidable (∃ y ∈ S.tri x, 0 < S.dm y))
/-- goes through all subsets of `A`, so it is useful only for very small examples -/
instance decConn : Decidable S.Conn :=
  decidable_of_iff (S.A.Nonempty ∧ ∀ B ∈ S.A.powerset, S.Closed B → B.Nonempty → B = S.A)
    ⟨fun h => ⟨h.1, fun B hB => h.2 B (Finset.mem_powerset.2 hB.1.1) hB⟩,
     fun h => ⟨h.1, fun B _ => h.2 B⟩⟩
instance decGlued [DecidableEq V] : Decidable S.Glued :=
  decidable_of_iff
    ((∀ x ∈ S.A, S.nx x ∈ S.A) ∧ (∀ x ∈ S.A, S.nx (S.nx (S.nx x)) = x) ∧
      (∀ x ∈ S.A, S.nx x ≠ x) ∧ (∀ x ∈ S.A, S.lk (S.lk x) = x) ∧
      (∀ x ∈ S.A, S.Link x → S.org (S.lk x) = S.dst x) ∧
      (∀ x ∈ S.A, 0 < S.dm x → ¬ S.Link x) ∧ (∀ x ∈ S.A, 0 < S.am x → ¬ S.Link x))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx => h.2.2.2.2.1 x hx.1 hx,
        h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
     fun h => ⟨h.nxA, h.nx3, h.nx1, h.lk2, fun x _ hx => h.ends x hx, h.dmW, h.amW⟩⟩

end Dec

end Reg

/-- `Reach r d S T`: allowed flips lead from `S` to `T` -/
inductive Reach {D V : Type} [DecidableEq D] (r : Rule V) (d : D) (S : Reg D V) : Reg D V → Prop
  | refl : Reach r d S S
  | step {T : Reg D V} {x : D} (h : Reach r d S T) (hf : T.Flp x) (hx : T.Free d x) :
      Reach r d S (T.flip r x)

/-- **Theorem 2.8 for the complex `S` and the root `d`**: if `w ≤ 3 k + 2` for the
weight `w` of `S`, then after some allowed flips there is a good set of at most `k` vertices -/
def Reg.Kf {D V : Type} [DecidableEq D] (S : Reg D V) (r : Rule V) (d : D) : Prop :=
  ∀ k : ℕ, S.val6 ≤ 18 * k + 6 →
    ∃ T : Reg D V, Reach r d S T ∧ ∃ G : Finset V, G.card ≤ k ∧ T.Good G d

/-! ## Lemmas that only unfold a definition -/
namespace Reg
variable {D V : Type}

section
variable (S : Reg D V) (B C : Finset D) (e a : D → ℕ) (x : D)

@[simp] theorem res_A : (S.res B).A = B := rfl
@[simp] theorem res_nx : (S.res B).nx = S.nx := rfl
@[simp] theorem res_lk : (S.res B).lk = S.lk := rfl
@[simp] theorem res_org : (S.res B).org = S.org := rfl
@[simp] theorem res_ang : (S.res B).ang = S.ang := rfl
@[simp] theorem res_dm : (S.res B).dm = S.dm := rfl
@[simp] theorem res_am : (S.res B).am = S.am := rfl
@[simp] theorem res_pv : (S.res B).pv x = S.pv x := rfl
@[simp] theorem res_dst : (S.res B).dst x = S.dst x := rfl
@[simp] theorem res_rot : (S.res B).rot x = S.rot x := rfl
@[simp] theorem res_back : (S.res B).back x = S.back x := rfl
@[simp] theorem res_res : (S.res B).res C = S.res C := rfl
@[simp] theorem res_self : S.res S.A = S := rfl

@[simp] theorem more_A : (S.more e a).A = S.A := rfl
@[simp] theorem more_nx : (S.more e a).nx = S.nx := rfl
@[simp] theorem more_lk : (S.more e a).lk = S.lk := rfl
@[simp] theorem more_org : (S.more e a).org = S.org := rfl
@[simp] theorem more_ang : (S.more e a).ang = S.ang := rfl
@[simp] theorem more_dm : (S.more e a).dm x = S.dm x + e x := rfl
@[simp] theorem more_am : (S.more e a).am x = S.am x + a x := rfl
@[simp] theorem more_pv : (S.more e a).pv x = S.pv x := rfl
@[simp] theorem more_dst : (S.more e a).dst x = S.dst x := rfl
@[simp] theorem more_link : (S.more e a).Link x ↔ S.Link x := Iff.rfl

/-- `tot` with any `DecidableEq V` -/
theorem tot_eq [DecidableEq V] (v : V) : S.tot v = ∑ x ∈ S.A with S.org x = v, S.ang x := by
  unfold tot
  exact Finset.sum_congr (by ext y; simp only [Finset.mem_filter]) fun _ _ => rfl

theorem mem_labels {S : Reg D V} {ln : V → ℕ} {i : ℕ} :
    i ∈ S.labels ln ↔ ∃ x ∈ S.A, ln (S.org x) = i := by
  simp only [labels, Finset.mem_image]

/-- the two darts of the new link are those of the old one, in one of two orders -/
theorem s1_s2 (r : Rule V) (s : D) :
    (S.s1 r s = s ∧ S.s2 r s = S.lk s) ∨ (S.s1 r s = S.lk s ∧ S.s2 r s = s) := by
  cases h : S.swb r s <;> simp [s1, s2, h]
end

section
variable [DecidableEq D] (S : Reg D V) (B : Finset D) (e a : D → ℕ) (r : Rule V) (s x : D)

@[simp] theorem res_tri : (S.res B).tri x = S.tri x := rfl
@[simp] theorem more_tri : (S.more e a).tri x = S.tri x := rfl
@[simp] theorem flip_A : (S.flip r s).A = S.A := rfl
@[simp] theorem flip_lk : (S.flip r s).lk = S.lk := rfl
@[simp] theorem flip_dm : (S.flip r s).dm = S.dm := rfl
@[simp] theorem flip_am : (S.flip r s).am = S.am := rfl
@[simp] theorem flip_link : (S.flip r s).Link x ↔ S.Link x := Iff.rfl
/-- a flip in a part is the flip in `S`, restricted to the part; this is why `nx` and `lk` are total
functions -/
theorem flip_res : (S.res B).flip r s = (S.flip r s).res B := rfl
theorem flip_more : (S.more e a).flip r s = (S.flip r s).more e a := rfl

variable {S B s x} {y : D}

theorem mem_tri : y ∈ S.tri x ↔ y = x ∨ y = S.nx x ∨ y = S.pv x := by
  simp only [tri, Finset.mem_insert, Finset.mem_singleton]
theorem mem_W : x ∈ S.W ↔ S.Wall x := by
  simp only [W, Wall, Finset.mem_filter]
theorem mem_Lks : x ∈ S.Lks ↔ S.Link x := by
  simp only [Lks, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
theorem mem_exits : x ∈ S.exits B ↔ x ∈ B ∧ S.Link x ∧ S.lk x ∉ B := by
  simp only [exits, Finset.mem_filter]
theorem hit_iff {G : Finset V} :
    S.Hit G x ↔ S.org x ∈ G ∨ S.dst x ∈ G ∨ S.org (S.pv x) ∈ G := by
  simp only [Hit, mem_tri, exists_eq_or_imp, exists_eq_left, dst]
end

end Reg

end VertexGuards
