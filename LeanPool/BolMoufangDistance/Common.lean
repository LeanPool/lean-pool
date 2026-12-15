/-
Copyright (c) 2026 Yi Taifeng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Taifeng
-/

-- Modified for Lean Pool.

module

/-!
# Loop identities, finite enumerations, and table distance
-/

@[expose] public section

namespace BolDistance

/-- A loop has a two-sided identity and each left or right division problem has a unique solution. -/
def IsLoop {α : Type} (op : α → α → α) : Prop :=
  (∃ e, (∀ x, op e x = x) ∧ (∀ x, op x e = x)) ∧
  (∀ x z, ∃ y, op x y = z ∧ ∀ t, op x t = z → t = y) ∧
  (∀ y z, ∃ x, op x y = z ∧ ∀ t, op t y = z → t = x)

/-- A left Bol loop satisfies x (y (x z)) = (x (y x)) z. -/
def IsLeftBol {α : Type} (op : α → α → α) : Prop :=
  IsLoop op ∧ ∀ x y z, op x (op y (op x z)) = op (op x (op y x)) z

/-- A right Bol loop satisfies ((z x) y) x = z ((x y) x). -/
def IsRightBol {α : Type} (op : α → α → α) : Prop :=
  IsLoop op ∧ ∀ x y z, op (op (op z x) y) x = op z (op (op x y) x)

/-- The multiplication associates on every ordered triple. -/
def AssociativeOp {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z, op (op x y) z = op x (op y z)

/-- A flexible multiplication satisfies (xy)x = x(yx) for every x and y. -/
def FlexibleOp {α : Type} (op : α → α → α) : Prop :=
  ∀ x y, op (op x y) x = op x (op y x)

/-- An isomorphism is a bijection of the carrier preserving multiplication. -/
def Isomorphic {α : Type} (f g : α → α → α) : Prop :=
  ∃ φ : α → α, (∀ x y, φ x = φ y → x = y) ∧ (∀ y, ∃ x, φ x = y) ∧
    ∀ x y, φ (f x y) = g (φ x) (φ y)

/-- A finite carrier is listed exactly once, in any order. -/
def IsEnumeration {α : Type} (xs : List α) : Prop :=
  xs.Nodup ∧ ∀ a, a ∈ xs

/-- Number of ordered pairs in the listed square at which the two products disagree. -/
def tableDistance {α : Type} [DecidableEq α] (xs : List α) (f g : α → α → α) : Nat :=
  (xs.map fun x => xs.countP (fun y => decide (f x y ≠ g x y))).foldr Nat.add 0

end BolDistance
