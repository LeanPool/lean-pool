/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Points, rectangles, cells and bricks -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing

/-- Center and width of a rectangle. No sign requirements here. -/
@[ext] structure Rect (d : ℕ) where
  /-- The coordinates of the center of the rectangle. -/
  c : Fin d → ℝ
  /-- The widths `w` of the rectangle in each of the `d` coordinates. -/
  w : Fin d → ℝ

/-- Real vectors of length `d`. -/
abbrev Point (d : ℕ) := Fin d → ℝ
/-- The six-element tag index type. -/
abbrev Tag := Fin 6
/-- Real vectors indexed by tags. -/
abbrev Tags := Tag → ℝ
/-- Ballast then tags; tag zero is H. -/
abbrev Axis (d : ℕ) := Fin d ⊕ Tag

/-- Real vectors indexed by the optional axes in dimension `d`. -/
abbrev Momentum (d : ℕ) := Option (Axis d) → ℝ

namespace Rect

variable {d : ℕ}

/-- Membership of a point in a rectangle, coordinatewise within half the width of the centre. -/
def Mem (R : Rect d) (x : Point d) : Prop :=
  ∀ i, |x i - R.c i| ≤ R.w i / 2

/-- The volume of a rectangle, the product of its widths. -/
def vol (R : Rect d) : ℝ := ∏ i, R.w i

/-- The rectangle with the same centre and widths scaled by `1 - σ`. -/
def core (R : Rect d) (σ : ℝ) : Rect d :=
  ⟨R.c, fun i ↦ (1 - σ) * R.w i⟩

end Rect

/-- Numeric parameters; further scale constraints to be imposed externally.
Convention: d large; s small (e.g., exp(-d^.2)); choose radial levels in
[zmin,M]. epsilon very small even vs 1/M.
-/
structure Env where
  /-- The dimension `d` of the environment. -/
  d : ℕ
  /-- The real parameter `s` of the environment. -/
  s : ℝ
  /-- The real lower bound `zmin` of the range of `z`. -/
  zmin : ℝ
  /-- The real upper bound `M` of the range of `z`. -/
  M : ℝ
  /-- The real parameter `eps`, very small even compared with `1/M`. -/
  eps : ℝ

/-- Y vertical share center, essentially pinned on paths. -/
def Env.delta (e : Env) : ℝ := e.eps * e.s ^ 20

/-- Path endpoint tag trim fraction. -/
def Env.guard (e : Env) : ℝ := e.s ^ 5

/-- Fine fraction for activation certificate premises. -/
def Env.margin (e : Env) : ℝ := e.s ^ 100

/-- Radius/gap coarse marker (upper bound on e.g. cell ballast widths). -/
def Env.dust (e : Env) : ℝ := e.s ^ 1000

/-- Numeric regime sufficient for basic housing geometry. -/
structure Env.Valid (e : Env) : Prop where
  d_lo : 1000 ≤ (e.d : ℝ)
  s_pos : 0 < e.s
  s_hi : (e.d : ℝ) ^ 2 * e.s ≤ 1
  z_lo : 1 / e.s ^ 1000 ≤ e.zmin
  m_lo : e.zmin ≤ e.M
  eps_pos : 0 < e.eps
  eps_hi : e.eps * e.M ^ 10 ≤ 1

/-- Slot sector data. `z` is nominal level of each ballast coordinate;
so under validity/admissibility, in the section at vertical coordinate 1,
the Euclidean norm is close in ratio to `√d * z`. -/
@[ext] structure Cell (d : ℕ) where
  /-- The nominal level of each ballast coordinate of the cell. -/
  z : ℝ
  /-- The tags of the cell. -/
  tag : Tags
  /-- The rectangle in dimension `d` attached to the cell. -/
  box : Rect d

/-- Multiplier sector data. Under admissibility the active shift is a signed unit;
`box` is measured per unit of active-tag travel. -/
@[ext] structure Brick (d : ℕ) where
  /-- The active tag of the brick. -/
  active : Tag
  /-- The shift tags of the brick, a signed unit in the active tag under admissibility. -/
  shift : Tags
  /-- The rectangle of the brick, measured per unit of active-tag travel. -/
  box : Rect d

/-- Instance with H re-centered (for the two parities). -/
def Cell.withH {d} (x : Cell d) (h : ℝ) : Cell d :=
  { x with tag := fun i => if i = 0 then h else x.tag i }

/-- Bounds on the `z` value, tags, centre and widths of a cell relative to the environment. -/
structure GoodCell (e : Env) (x : Cell e.d) : Prop where
  z_lo : e.zmin ≤ x.z
  z_hi : x.z ≤ e.M
  tag_bdd (i) : |x.tag i| ≤ e.d
  near (i) : |x.box.c i - x.z| ≤ e.dust
  lo (i) : 1 / e.M ≤ x.box.w i
  hi (i) : x.box.w i ≤ e.dust

/-- Bounds on the shift, position and widths of a brick relative to the environment. -/
structure GoodBrick (e : Env) (b : Brick e.d) : Prop where
  step : |b.shift b.active| = 1
  shift_bdd (i) : |b.shift i| ≤ 2 * e.d
  far (i) : |b.box.c i| ≤ e.M
  lo (i) : 1 / e.M ≤ b.box.w i
  hi (i) : b.box.w i ≤ e.dust

/-- Homogeneous cell condition; trims tags by fraction `t` when requested. -/
structure CellCone (e : Env) (x : Cell e.d)
    (v : Momentum e.d) (t : ℝ := 0) : Prop where
  r0 : 0 ≤ v none
  tags (i) : |v (some (.inr i)) - v none * x.tag i| ≤ v none * ((1 - t) * e.eps / 2)
  ball (i) : |v (some (.inl i)) - v none * x.box.c i| ≤ v none * (x.box.w i / 2)

/-- The momentum component along the active tag axis of the brick times the brick's active shift. -/
def Brick.travel {d} (b : Brick d) (v : Momentum d) : ℝ :=
  v (some (.inr b.active)) * b.shift b.active

/-- Homogeneous brick condition keyed to the signed active coordinate.
Inactive-tag errors are much smaller than tag widths. -/
structure BrickCone (e : Env) (b : Brick e.d) (v : Momentum e.d) :
    Prop where
  travel_nonneg : 0 ≤ b.travel v
  vertical :
    |v none - b.travel v * e.delta| ≤ b.travel v * e.delta * e.s ^ 10
  tags (i) : |v (some (.inr i)) - b.travel v * b.shift i| ≤
    b.travel v * e.eps * e.s ^ 10
  ball (i) : |v (some (.inl i)) - b.travel v * b.box.c i| ≤
    b.travel v * (b.box.w i / 2)

/-- Payload up to a common mass normalization, per nominal
volume times nominal density. -/
def Cell.payload {d} (x : Cell d) : ℝ :=
  x.box.vol / x.z ^ (d + 8)

/-- One whole primitive stack. Slots have color; cell depends only on color.
No model-mass normalization included. -/
structure Stock (d : ℕ) where
  /-- The finite type of colors of the stock. -/
  C : Type
  [cfin : Finite C]
  /-- The cell attached to each color. -/
  cell : C → Cell d
  /-- The finite type indexing the multiplier bricks. -/
  Y : Type
  [yfin : Finite Y]
  /-- The brick attached to each element of `Y`. -/
  brick : Y → Brick d
  /-- The finite type of slots of the stock. -/
  slot : Type
  [sfin : Finite slot]
  /-- The color of each slot. -/
  color : slot → C

attribute [instance] Stock.cfin Stock.yfin Stock.sfin

/-- The cell of slot `i`, determined by its colour. -/
def Stock.place {d} (S : Stock d) (i : S.slot) : Cell d := S.cell (S.color i)

/-- Basic admissibility; counts deliberately capped **without** tag-width
losses. -/
structure Fits (e : Env) (S : Stock e.d) : Prop where
  cells (c) : GoodCell e (S.cell c)
  bricks (y) : GoodBrick e (S.brick y)
  tag_h (c) : (S.cell c).tag 0 = 0
  shift_h (y) : (S.brick y).shift 0 = 0
  inhabited : Nonempty S.slot
  count_cell : Nat.card S.C ≤ e.M
  count_brick : Nat.card S.Y ≤ e.M
  count_slot : Nat.card S.slot ≤ e.M

/-- Integer tables indexed by two slots and an element of `S.Y`. -/
abbrev Stock.Table {d} (S : Stock d) := S.slot → S.slot → S.Y → ℤ

/-- Trit gate, shape `z x y` (target slot, source slot, fuel label).
Support restriction by exact tag centers. -/
structure Gate {d} (S : Stock d) (G : S.Table) : Prop where
  trit (z x y) : |G z x y| ≤ 1
  tags {z x y} : G z x y ≠ 0 →
    ∀ i, (S.place z).tag i - (S.place x).tag i = (S.brick y).shift i

end OAI.NumberTheory.EllipticRank.Housing
