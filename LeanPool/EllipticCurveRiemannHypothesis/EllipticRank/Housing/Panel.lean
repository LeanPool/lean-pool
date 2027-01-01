/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Bounds
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Ratio

/-! # Pieces, their tables and unions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing

open scoped Classical in
/-- Nominal total mass (in payload units). -/
def Stock.weight {d} (S : Stock d) (X : Set S.slot) : ℝ :=
  ∑ᶠ x, X.indicator (fun x => (S.place x).payload) x

open scoped Classical in
/-- Local activation on a piece, intended X-load through its slot support. -/
@[ext] structure Piece {d} (S : Stock d) where
  /-- The set of slots on the `x` side of the piece. -/
  xs : Set S.slot
  /-- The set of `Y` indices belonging to the piece. -/
  ys : Set S.Y
  /-- The set of slots on the `z` side of the piece. -/
  zs : Set S.slot
  /-- The ternary edge relation on two slots and an element of `S.Y`. -/
  edge : S.slot → S.Y → S.slot → Prop

namespace Piece

variable {d : ℕ} {S : Stock d}

open scoped Classical in
/-- The table equal to `1` exactly on the edges of the piece. -/
def table (P : Piece S) : S.Table := fun z x y => if P.edge x y z then 1 else 0
open scoped Classical in
@[simp] theorem table_ne {P : Piece S} {z x y} :
    P.table z x y ≠ 0 ↔ P.edge x y z := by simp [table]

open scoped Classical in
/-- Edges of the piece use its vertex sets, and tag differences equal the shift of the brick. -/
structure Good (P : Piece S) : Prop where
  x {x y z} : P.edge x y z → x ∈ P.xs
  y {x y z} : P.edge x y z → y ∈ P.ys
  z {x y z} : P.edge x y z → z ∈ P.zs
  tags {x y z} : P.edge x y z →
    ∀ i, (S.place z).tag i - (S.place x).tag i = (S.brick y).shift i

open scoped Classical in
theorem Good.gate {P : Piece S} (hp : P.Good) : Gate S P.table :=
  ⟨fun _ _ _ => by unfold table; split <;> decide, fun h => hp.tags (table_ne.mp h)⟩

open scoped Classical in
/-- The union of a family of pieces. -/
def union {K : Type} (P : K → Piece S) : Piece S where
  xs := ⋃ k, (P k).xs
  ys := ⋃ k, (P k).ys
  zs := ⋃ k, (P k).zs
  edge x y z := ∃ k, (P k).edge x y z

open scoped Classical in
/-- The vertex sets of different members of the family are disjoint. -/
structure Split {K : Type} (P : K → Piece S) : Prop where
  x {i j x} : x ∈ (P i).xs → x ∈ (P j).xs → i = j
  y {i j y} : y ∈ (P i).ys → y ∈ (P j).ys → i = j
  z {i j z} : z ∈ (P i).zs → z ∈ (P j).zs → i = j

end Piece

open scoped Classical in
/-- Batch of matrix activation tiles. -/
structure Panel (e : Env) (S : Stock e.d) where
  /-- The finite type indexing the columns of the panel. -/
  I : Type -- columns
  /-- The finite type indexing the rows of the panel. -/
  R : Type -- rows
  /-- The finite type indexing the pairs, written `J`. -/
  J : Type -- pairs
  /-- The finite type indexing the tiles. -/
  T : Type -- tiles
  [finI : Finite I]
  [finR : Finite R]
  [finJ : Finite J]
  [finT : Finite T]
  /-- The tile to which each pair belongs. -/
  tile : J → T
  /-- The set of slots placed at each column and pair. -/
  X : I → J → Set S.slot
  /-- The set of `S.Y` elements placed at each row, column and tile. -/
  Y : R → I → T → Set S.Y
  /-- The set of slots placed at each row and pair. -/
  Z : R → J → Set S.slot
  /-- The real parameter `z` of the panel. -/
  z : ℝ
  /-- The real parameter `t` of the panel. -/
  t : ℝ
  /-- The tags `tag` of the panel. -/
  tag : Tags
  /-- The shift tags of the panel. -/
  shift : Tags
  /-- The active tag of the panel. -/
  active : Tag
  /-- The point `w` in dimension `e.d` of the panel. -/
  w : Point e.d
  /-- The point `c` assigned to each pair. -/
  c : J → Point e.d
  /-- The point `b` assigned to each tile. -/
  b : T → Point e.d
  /-- The real score on points attached to each pair, on the `x` side. -/
  fx : J → Point e.d → ℝ
  /-- The real score on points attached to each tile, on the `y` side. -/
  fy : T → Point e.d → ℝ
  /-- The real score on points attached to each pair, on the `z` side. -/
  fz : J → Point e.d → ℝ

open scoped Classical in
attribute [instance] Panel.finI Panel.finR Panel.finJ Panel.finT

variable {e : Env} {S : Stock e.d}

namespace Panel

variable (A : Panel e S)

open scoped Classical in
/-- The indices `j` whose tile is `u`. -/
abbrev Pairs (u : A.T) := {j // A.tile j = u}

open scoped Classical in
/-- The rectangle with centre `A.c j` and widths `A.w`. -/
def rx (j : A.J) : Rect e.d := ⟨A.c j, A.w⟩
open scoped Classical in
/-- The rectangle with centre `A.b u` and widths scaled by `A.t`. -/
def ry (u : A.T) : Rect e.d := ⟨A.b u, fun i => A.t * A.w i⟩

open scoped Classical in
/-- The rectangle centred at the sum of the two centres, with widths scaled by `1 + A.t`. -/
def rz (j : A.J) : Rect e.d :=
  ⟨A.c j + A.b (A.tile j), fun i => (1 + A.t) * A.w i⟩
open scoped Classical in
/-- The product of the widths divided by `A.z ^ (e.d + 8)`. -/
def payload : ℝ := (∏ i, A.w i) / A.z ^ (e.d + 8)

open scoped Classical in
/-- Is there a gate term connecting these three groups of slots/fuels? -/
def Touches (P : Piece S) (i : A.I) (j : A.J) (r : A.R) (i' : A.I)
    (u : A.T) (r' : A.R) (j' : A.J) : Prop :=
  ∃ x ∈ A.X i j, ∃ y ∈ A.Y r i' u, ∃ z ∈ A.Z r' j', P.edge x y z

open scoped Classical in
/-- Nominal panel template. `rx ry rz` are matched boxes for momentum
addition (widths proportional to each other and to nominal levels); groups
(`X Y Z`) should cover their cores. For surviving momentum triples: generally
demand a strict score inequality, except for *matched* triples (compatible
indices), where scores add up exactly. For matched indices the gate includes
all terms. The `cols` condition limits copies sharing a tile (so sharing
fuel group); `rows` ensures sufficient aspect ratio. -/
structure Valid (P : Piece S) : Prop where
  z_lo : e.zmin ≤ A.z
  z_hi : A.z ≤ e.M
  t_lo : e.s ≤ A.t
  t_hi : A.t ≤ 10
  tag_bdd (i) : |A.tag i| ≤ e.d
  shift_bdd (i) : |A.shift i| ≤ 2 * e.d
  shift_step : |A.shift A.active| = 1
  shift_zero : A.shift 0 = 0
  w_lo (i) : 1 / e.M ≤ A.w i
  w_hi (i) : A.w i ≤ 1
  c_near (j i) : |A.c j i - A.z| ≤ 1
  b_near (u i) : |A.b u i - A.t * A.z| ≤ 1
  cols (u) : Nat.card (A.Pairs u) ≤ e.s ^ 21000 * Nat.card A.I
  rows : (1 - e.s^2) * Nat.card A.I * (1 + A.t)^8 ≤ Nat.card A.R
  room (i j) : Up e.margin (S.weight (A.X i j)) A.payload
  inside_x (i j) : A.X i j ⊆ P.xs
  inside_y (r i u) : A.Y r i u ⊆ P.ys
  inside_z (r j) : A.Z r j ⊆ P.zs
  full (x) : x ∈ P.xs → ∃ i j, x ∈ A.X i j
  interchange_x (i j) {x x' y z} :
    x ∈ A.X i j → x' ∈ A.X i j → P.edge x y z → P.edge x' y z
  interchange_y (r i u) {x y y' z} :
    y ∈ A.Y r i u → y' ∈ A.Y r i u → P.edge x y z → P.edge x y' z
  interchange_z (r j) {x y z z'} :
    z ∈ A.Z r j → z' ∈ A.Z r j → P.edge x y z → P.edge x y z'
  match_edge (i r j) {x y z} : x ∈ A.X i j → y ∈ A.Y r i (A.tile j) → z ∈ A.Z r j →
    P.edge x y z
  cover_x (i j p) : ((A.rx j).core e.margin).Mem p →
    ∃ x ∈ A.X i j, (S.place x).tag = A.tag ∧ (S.place x).box.Mem p
  cover_y (r i u p) : ((A.ry u).core e.margin).Mem p →
    ∃ y ∈ A.Y r i u, (S.brick y).active = A.active ∧
      (S.brick y).shift = A.shift ∧ (S.brick y).box.Mem p
  cover_z (r j p) : ((A.rz j).core e.margin).Mem p →
    ∃ z ∈ A.Z r j, (S.place z).tag = A.tag + A.shift ∧ (S.place z).box.Mem p
  fx_cont (j) : Continuous (A.fx j)
  fy_cont (u) : Continuous (A.fy u)
  fz_cont (j) : Continuous (A.fz j)
  score_eq (j p q) : A.fx j p + A.fy (A.tile j) q = A.fz j (p + q)
  select {i j r i' u r' j'} :
    A.Touches P i j r i' u r' j' →
    ∀ p q, ((A.rx j).core e.margin).Mem p → ((A.ry u).core e.margin).Mem q →
      ((A.rz j').core e.margin).Mem (p + q) →
      A.fx j p + A.fy u q ≤ A.fz j' (p + q) →
      i = i' ∧ r = r' ∧ j = j' ∧ A.tile j = u

end Panel

open scoped Classical in
/-- A finite family of pieces with disjoint vertex sets, each good and equipped with a valid panel.
-/
structure Pack (e : Env) (S : Stock e.d) where
  /-- The finite type indexing the pieces of the pack. -/
  K : Type
  [fin : Finite K]
  /-- The piece of the stock at each index, forming a split family of good pieces. -/
  P : K → Piece S
  split : Piece.Split P
  good (k) : (P k).Good
  /-- The panel for each index, valid for the corresponding piece. -/
  A : K → Panel e S
  valid (k) : (A k).Valid (P k)

open scoped Classical in
attribute [instance] Pack.fin

open scoped Classical in
/-- The union of the pieces of a pack. -/
def Pack.out (M : Pack e S) : Piece S := Piece.union M.P

open scoped Classical in
/-- The given piece can be assembled as a disjoint union of panel-valid good pieces. -/
def Piece.Packed (e : Env) {S : Stock e.d} (P : Piece S) : Prop :=
  ∃ M : Pack e S, P = M.out

end OAI.NumberTheory.EllipticRank.Housing
