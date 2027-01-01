/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Inventory
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Weight
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Pack

/-! # Width, centre and jump rules for cells -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise

variable {p : Stage}

open scoped Classical in
/-- Slot group at a common cell with characteristic width and many copies if nonempty. -/
structure Bobbin (p : Stage) where
  /-- The set of slots in the group, all lying at the common cell. -/
  xs : Set (Slot p)
  /-- The common cell of the slots, good for `p.e` with zero first tag. -/
  cell : Cell p.e.d
  same (x) : x ∈ xs → x.booth = cell
  good : GoodCell p.e cell
  zero : cell.tag 0 = 0
  bound : cell.z ≤ p.e.zmin^50
  width (i) : Close (p.e.s^480) (cell.box.w i) (p.dust * p.mesh / p.e.zmin * cell.z)
  many : xs.Nonempty → 1 ≤ p.e.s^21000 * Nat.card xs

namespace Bobbin

variable (X Z : Bobbin p)

open scoped Classical in
/-- The relative change `Z.cell.z / X.cell.z - 1` of the `z` coordinate. -/
def jump := Z.cell.z/X.cell.z - 1

open scoped Classical in
/-- Suitable aspect ratio and tag step. -/
structure Sends (a : Tag) : Prop where
  lo : 1/4 ≤ X.jump Z
  hi : X.jump Z ≤ 10
  active : |Z.cell.tag a - X.cell.tag a| = 1
  rows : Close (p.e.s^10) (Nat.card X.xs * (1 + X.jump Z)^8) (Nat.card Z.xs)

open scoped Classical in
@[scoped lcash_rule] theorem z_rule : p.e.zmin ≤ X.cell.z ∧ X.cell.z ≤ p.e.zmin^50 :=
  ⟨X.good.z_lo,X.bound⟩

open scoped Classical in
@[scoped lcash_rule] theorem width_rule (i) :
    factor2 (X.cell.box.w i) (p.dust * p.mesh / p.e.zmin * X.cell.z) :=
  (X.width i).coarse (by grows)

open scoped Classical in
@[scoped lcash_rule] theorem center_rule (i) :
    X.cell.z - p.e.dust ≤ X.cell.box.c i ∧ X.cell.box.c i ≤ X.cell.z + p.e.dust := by
  constructor <;> cash only [X.good.near i]

open scoped Classical in
theorem ratio : 1 + X.jump Z = Z.cell.z / X.cell.z := by unfold jump; ring

open scoped Classical in
theorem width_ge (i) :
    (1-p.e.margin)*((1+X.jump Z)*X.cell.box.w i) ≤ Z.cell.box.w i := by
  have c := (X.width i).mul_left (show 0 ≤ 1+X.jump Z by rw [ratio]; grows)
  have e (w : ℝ) : (1+X.jump Z)*(w * X.cell.z) = w*Z.cell.z := by
    rw [ratio]
    field_simp [show X.cell.z ≠ 0 by grows]
  rw [e] at c
  exact ((c.trans (Z.width i).symm).widen (by grows)).up.lower

open scoped Classical in
theorem shift_near (i) :
    |(Z.cell.box.c - X.cell.box.c) i - X.jump Z*X.cell.z| ≤ 1 := by
  rw [Pi.sub_apply,jump,sub_mul,div_mul_cancel₀ _ (by grows)]
  cash only [X.good.near i,Z.good.near i,show p.e.dust ≤ 1/2 by grows]

open scoped Classical in
/-- Cable panel pattern, unique fuel per pair. -/
def line (a : Tag) : Piece p.stock where
  xs := X.xs
  zs := Z.xs
  ys := {y | ∃ x ∈ X.xs, ∃ z ∈ Z.xs, y = Sum.inl (x,z,a)}
  edge x y z := x ∈ X.xs ∧ z ∈ Z.xs ∧ y = Sum.inl (x,z,a)

namespace Sends

variable {X Z : Bobbin p} {a : Tag} (h : X.Sends Z a)
include h

open scoped Classical in
theorem plug : GoodBrick p.e (Cable.plug X.cell Z.cell a) where
  step := h.active
  shift_bdd i := by
    change |Z.cell.tag i - X.cell.tag i| ≤ _
    cash only [X.good.tag_bdd i,Z.good.tag_bdd i]
  far i := by change |Z.cell.box.c i - X.cell.box.c i| ≤ _; grows
  lo i := by change _ ≤ X.jump Z * X.cell.box.w i; grows [h.lo]
  hi i := by change X.jump Z * X.cell.box.w i ≤ _; grows [h.lo,h.hi]

open scoped Classical in
theorem brick {x z} (hx : x ∈ X.xs) (hz : z ∈ Z.xs) :
    p.stock.brick (.inl (x,z,a) : Label p) = Cable.plug X.cell Z.cell a := by
  rw [cable_eq, X.same _ hx, Z.same _ hz]
  rw [X.same _ hx, Z.same _ hz]
  exact h.plug

open scoped Classical in
theorem good : (X.line Z a).Good where
  x g := g.1
  z g := g.2.1
  y g := ⟨_,g.1,_,g.2.1,g.2.2⟩
  tags := by
    rintro x _ z ⟨hx,hz,rfl⟩ i
    rw [h.brick hx hz,stock_place,stock_place,Z.same _ hz,X.same _ hx]
    rfl

end Sends
end Bobbin
end OAI.NumberTheory.EllipticRank.Geo
