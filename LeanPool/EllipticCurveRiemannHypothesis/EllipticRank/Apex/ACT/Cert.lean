/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Angular

/-! # Certificates and specifications for groupings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind

open scoped Classical in
/-- Single activation problem. Inputs x,y outputs z. Output z reads sum of
products along edge projected to its sector. y the multiplier inputs (may be shared
across repetitions). -/
structure Problem (ι : Type) [Fintype ι] where
  /-- The finite type of `x` inputs of the problem. -/
  X : Type
  /-- The finite type of `y` inputs, the multiplier inputs of the problem. -/
  Y : Type
  /-- The finite type of `z` indices of the problem. -/
  Z : Type
  [xfin : Finite X]
  [yfin : Finite Y]
  [zfin : Finite Z]
  /-- The sector assigned to each `x` input. -/
  sx : X → Sector ι
  /-- The sector assigned to each `y` input. -/
  sy : Y → Sector ι
  /-- The sector assigned to each `z` index. -/
  sz : Z → Sector ι
  /-- The ternary edge relation on triples from `X`, `Y` and `Z`. -/
  edge : X → Y → Z → Prop

open scoped Classical in
attribute [instance] Problem.xfin Problem.yfin Problem.zfin

variable {ι : Type} [Fintype ι]

open scoped Classical in
/-- Equilibrium range for propagating costs. -/
def Problem.Range (A : Problem ι) (a b : ℝ) : Prop :=
  ∀ x y z, A.edge x y z →
  ∀ p ∈ (A.sx x).cone, ∀ q ∈ (A.sy y).cone,
    p + q ∈ (A.sz z).cone → (p + q) none = 1 → q none ∈ Set.Icc a b

open scoped Classical in
/-- Group inputs (for forming sums) and outputs
(with same raw polynomial before angular projection). -/
structure Grouping (A : Problem ι) where
  /-- The finite type of grouped `x` inputs. -/
  X : Type
  /-- The finite type of grouped `y` inputs. -/
  Y : Type
  /-- The finite type of grouped `z` outputs. -/
  Z : Type
  /-- The map sending each `x` input of `A` to its group. -/
  gx : A.X → X
  /-- The map sending each `y` input of `A` to its group. -/
  gy : A.Y → Y
  /-- The map sending each `z` index of `A` to its group. -/
  gz : A.Z → Z
  /-- The ternary relation on grouped triples from `X`, `Y` and `Z`. -/
  E : X → Y → Z → Prop
  [xfin : Finite X]
  [yfin : Finite Y]
  [zfin : Finite Z]

open scoped Classical in
attribute [instance] Grouping.xfin Grouping.yfin Grouping.zfin

variable {A : Problem ι}

open scoped Classical in
/-- The predicate that the edges of `A` are exactly those triples whose images under the grouping
satisfy `G.E`. -/
def Grouping.Valid (G : Grouping A) : Prop :=
  ∀ x y z, A.edge x y z ↔ G.E (G.gx x) (G.gy y) (G.gz z)

open scoped Classical in
/-- The predicate that some `x` with `G.gx x = g` has `p` in the cone of `A.sx x`. -/
def Grouping.CoverX (G : Grouping A) (g : G.X) (p : Mom ι) :=
  ∃ x, G.gx x = g ∧ p ∈ (A.sx x).cone

open scoped Classical in
/-- The predicate that some `y` with `G.gy y = g` has `p` in the cone of `A.sy y`. -/
def Grouping.CoverY (G : Grouping A) (g : G.Y) (p : Mom ι) :=
  ∃ y, G.gy y = g ∧ p ∈ (A.sy y).cone

open scoped Classical in
/-- The predicate that some `z` with `G.gz z = g` has `p` in the cone of `A.sz z`. -/
def Grouping.CoverZ (G : Grouping A) (g : G.Z) (p : Mom ι) :=
  ∃ z, G.gz z = g ∧ p ∈ (A.sz z).cone

namespace ACT

open scoped Classical in
/-- Common parameters: slack `q`, bin width `h`, y-share `δ`, supply scale
`P` (including for the microscopic grid) and mutable `axes`. -/
structure Spec (ι : Type) where
  /-- The real slack parameter `q`. -/
  q : ℝ
  /-- The real bin width parameter `h`. -/
  h : ℝ
  /-- The real `y`-share parameter `δ`. -/
  δ : ℝ
  /-- The real supply scale `P`, also used for the microscopic grid. -/
  P : ℝ
  /-- The finite set of mutable axes, drawn from `Option ι`. -/
  axes : Finset (Option ι)

open scoped Classical in
/-- The proposition that the specification `s` has positive and ordered `q`, `h`, `δ`, `q ≤ 1/10^6`,
`1 / s.q ≤ s.P`, and an axis set of size at most `12` containing `none`. -/
structure Spec.Valid (s : Spec ι) : Prop where
  q_pos : 0 < s.q
  q_le : s.q ≤ 1 / 10^6
  h_pos : 0 < s.h
  h_le : s.h ≤ s.q
  δ_pos : 0 < s.δ
  δ_le : s.δ ≤ s.q * s.h
  P_ge : 1 / s.q ≤ s.P
  axes_card : s.axes.card ≤ 12
  axes_none : none ∈ s.axes

open scoped Classical in
/-- Closed box, full widths. -/
def box (c w : Mom ι) : Set (Mom ι) := {p | ∀ k, |p k - c k| ≤ w k / 2}

open scoped Classical in
/-- One rectangular product with x, y and z group labels and box geometry.
`w` are x widths; `t` controls y widths and the row requirement;
`Rx`, `Ry` bound radii on x and y; `χ` for binning; scores `fx` etc.
for selecting products. -/
structure Block (G : Grouping A) where
  /-- The finite type indexing the columns of the block. -/
  I : Type -- columns
  /-- The finite type indexing the rows of the block. -/
  R : Type -- rows
  /-- The finite type indexing the lanes of the block. -/
  J : Type -- lanes
  [ifin : Finite I]
  [rfin : Finite R]
  [jfin : Finite J]
  /-- The grouped `x` input placed at each column and lane. -/
  x : I → J → G.X
  /-- The grouped `y` input placed at each row and column. -/
  y : R → I → G.Y
  /-- The grouped `z` output placed at each row and lane. -/
  z : R → J → G.Z
  /-- The real parameter `t` of the block. -/
  t : ℝ
  /-- The moment in `Mom ι` assigned to each lane. -/
  C : J → Mom ι
  /-- The moment parameter `D` of the block. -/
  D : Mom ι
  /-- The moment parameter `w` of the block. -/
  w : Mom ι
  /-- The real radius bound `Rx` on the `x` side. -/
  Rx : ℝ
  /-- The real radius bound `Ry` on the `y` side. -/
  Ry : ℝ
  /-- The face `χ` used for binning. -/
  χ : Face ι
  /-- The real score of each column, lane and moment, on the `x` side. -/
  fx : I → J → Mom ι → ℝ
  /-- The real score of each row, column and moment, on the `y` side. -/
  fy : R → I → Mom ι → ℝ
  /-- The real score of each row, lane and moment, on the `z` side. -/
  fz : R → J → Mom ι → ℝ

open scoped Classical in
attribute [instance] Block.ifin Block.rfin Block.jfin

namespace Block

variable {G : Grouping A} (B : Block G)

open scoped Classical in
/-- The width `B.w k` if `k` is an axis of `s`, and `(1 + B.t) * B.w k` otherwise. -/
def wz (s : Spec ι) (k : Option ι) : ℝ :=
  if k ∈ s.axes then B.w k else (1+B.t) * B.w k

open scoped Classical in
/-- Generous y-envelope in mutable dimensions. -/
def wy (s : Spec ι) (k : Option ι) : ℝ :=
  if k ∈ s.axes then 6 * B.w k / s.P else B.t * B.w k

open scoped Classical in
/-- The box of width `B.w` centered at `B.C j`. -/
def bx (j : B.J) := box (B.C j) B.w
open scoped Classical in
/-- The box of width `B.wy s` centered at `B.D`. -/
def by' (s : Spec ι) := box B.D (B.wy s)
open scoped Classical in
/-- The box of width `B.wz s` centered at `B.C j + B.D`. -/
def bz (s : Spec ι) (j : B.J) := box (B.C j + B.D) (B.wz s)

open scoped Classical in
/-- Claimed lower bound contribution (angular units, before loss). No multiplicity M here. -/
def claim : ℝ := Nat.card B.I * (Nat.card B.J : ℝ) * dens ι B.Rx * ∏ k : ι, B.w (some k)

open scoped Classical in
/-- Block level constraints. M allows for horizontal repetition. -/
structure Valid (s : Spec ι) (M : ℝ) : Prop where
  match_edge (i r j) : G.E (B.x i j) (B.y r i) (B.z r j)
  t_pos : 0 < B.t
  t_le : B.t ≤ s.P
  w_pos (k) : 0 < B.w k
  C_none (j) : B.C j none = 1
  D_none : B.D none = s.δ
  w_none : B.w none = s.h
  Rx_pos : 0 < B.Rx
  Ry_pos : 0 < B.Ry
  radius_x : ∀ j, ∀ p ∈ B.bx j, radius p ≤ B.Rx
  radius_y : ∀ p ∈ B.by' s, radius p ≤ B.Ry
  χ_y : ∀ p ∈ B.by' s, |B.χ p - 1| ≤ s.h / 8
  vert_y : ∀ p ∈ B.by' s, |p none - s.δ| ≤ s.q * s.δ
  cover_x : ∀ i j, ∀ p ∈ B.bx j, G.CoverX (B.x i j) p
  cover_y : ∀ r i, ∀ p ∈ B.by' s, G.CoverY (B.y r i) p
  cover_z : ∀ r j, ∀ p ∈ B.bz s j, G.CoverZ (B.z r j) p
  cols : s.P ^ 200 * Nat.card B.J * M ≤ Nat.card B.I
  rows : Nonempty B.J →
    (1 - s.q) * Nat.card B.I * (1+B.t)^s.axes.card *
      (1 + (B.Ry/B.Rx)^(dim ι+1) / B.t^dim ι) ≤ Nat.card B.R
  fx_cont (i j) : Continuous (B.fx i j)
  fy_cont (r i) : Continuous (B.fy r i)
  fz_cont (r j) : Continuous (B.fz r j)
  score_eq : ∀ i r j, ∀ p ∈ B.bx j, ∀ q ∈ B.by' s, p + q ∈ B.bz s j →
    B.fx i j p + B.fy r i q = B.fz r j (p+q)

end Block

open scoped Classical in
/-- Assembly of blocks. -/
structure Cert (A : Problem ι) where
  /-- The grouping of the problem `A` used by the certificate. -/
  G : Grouping A
  /-- The common parameters of the certificate. -/
  s : Spec ι
  /-- The finite type of keys indexing the blocks. -/
  Key : Type
  [finite_key : Finite Key]
  /-- The block over the grouping `G` assigned to each key. -/
  B : Key → Block G

open scoped Classical in
attribute [instance] Cert.finite_key

namespace Cert
variable (T : Cert A)

open scoped Classical in
/-- Claimed lower bound on standalone activation. -/
def claim : ℝ :=
  (1 - 10^4 * T.s.q) * Real.log 2 * ∑ᶠ k, (T.B k).claim

open scoped Classical in
/-- Inter-block compatibility of `χ` and strict score gap on nonmatches. -/
structure Valid (M : ℝ) : Prop where
  range : A.Range ((1 - T.s.q) * T.s.δ) ((1 + T.s.q) * T.s.δ)
  spec : T.s.Valid
  grouping : T.G.Valid
  block : ∀ k, (T.B k).Valid T.s M
  chi : ∀ a b c i j r i' r' j',
    T.G.E ((T.B a).x i j) ((T.B b).y r i') ((T.B c).z r' j') →
      (T.B a).χ = (T.B c).χ ∧ (T.B b).χ = (T.B c).χ
  select : ∀ a b c i j r i' r' j',
    T.G.E ((T.B a).x i j) ((T.B b).y r i') ((T.B c).z r' j') →
    ∀ p ∈ (T.B a).bx j, ∀ q ∈ (T.B b).by' T.s, p+q ∈ (T.B c).bz T.s j' →
    (T.B a).fx i j p + (T.B b).fy r i' q ≤ (T.B c).fz r' j' (p+q) →
      a = c ∧ b = c ∧ HEq i i' ∧ HEq r r' ∧ HEq j j'

end Cert

open scoped Classical in
/-- Activation certificate. Designed to give standalone activation ≥ claim
per copy on horizontal repetition by any number of copies through M (real).
Claim in unscaled entropy units (not angular: includes log 2). -/
def Activates (A : Problem ι) (M claim : ℝ) : Prop :=
  ∃ T : Cert A, T.Valid M ∧ claim ≤ T.claim

end ACT
end OAI.NumberTheory.EllipticRank.Apex
