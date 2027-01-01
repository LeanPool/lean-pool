/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.Algebra.BigOperators.Finprod
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Basic

/-! # Operations on stock tables -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing

open scoped Classical in
/-- Integer matrices indexed by the slots of a stock. -/
abbrev Stock.Scalar {d} (S : Stock d) := S.slot → S.slot → ℤ

section Scalar
variable {d : ℕ} (S : Stock d)

open scoped Classical in
/-- Signed partial permutation preserving color. -/
structure Scalar (u : S.Scalar) : Prop where
  trit (z x) : |u z x| ≤ 1
  row {z x x'} : u z x ≠ 0 → u z x' ≠ 0 → x = x'
  col {z z' x} : u z x ≠ 0 → u z' x ≠ 0 → z = z'
  color {z x} : u z x ≠ 0 → S.color z = S.color x

open scoped Classical in
/-- The identity matrix on the slots. -/
def Stock.identity : S.Scalar := fun z x => if z = x then 1 else 0

open scoped Classical in
/-- The product of two slot matrices. -/
def Stock.mul (u v : S.Scalar) : S.Scalar := fun z x => ∑ᶠ i, u z i * v i x

open scoped Classical in
/-- The action of a slot matrix on a table through its first index. -/
def Stock.post (u : S.Scalar) (G : S.Table) : S.Table :=
  fun z x y => ∑ᶠ i, u z i * G i x y

open scoped Classical in
/-- The action of a slot matrix on a table through its second index. -/
def Stock.pre (G : S.Table) (u : S.Scalar) : S.Table :=
  fun z x y => ∑ᶠ i, G z i y * u i x
end Scalar

open scoped Classical in
/-- Boxes interior-disjoint by separation. -/
def Rect.Apart {d} (R T : Rect d) : Prop :=
  ∃ i, (R.w i + T.w i) / 2 ≤ |R.c i - T.c i|

variable (e : Env) (S : Stock e.d)

open scoped Classical in
/-- Zero criterion: no nonzero-term path normalized to vertical endpoint 1. -/
def Missing (G : S.Table) : Prop :=
  ∀ z x y h, |h| ≤ 1 →
  ∀ p q, CellCone e ((S.place x).withH h) p →
    BrickCone e (S.brick y) q →
    CellCone e ((S.place z).withH h) (p + q) → (p + q) none = 1 →
    G z x y = 0

open scoped Classical in
/-- Every contributing link agrees with a predicted coefficient of the
raw triple product. Such links have interior-disjoint intermediate boxes, covering all
normalized path intermediates between tag-trimmed endpoints if required. -/
structure Vote (F G : S.Table) (z x : S.slot) (v y : S.Y) (c : ℤ) : Prop where
  agrees i : F z i v ≠ 0 → G i x y ≠ 0 → F z i v * G i x y = c
  apart i j : i ≠ j → F z i v ≠ 0 → G i x y ≠ 0 → F z j v ≠ 0 → G j x y ≠ 0 →
    (S.place i).box.Apart (S.place j).box
  cover : c ≠ 0 → ∀ h, |h| ≤ 1 →
    ∀ p q r, CellCone e ((S.place x).withH h) p e.guard →
      BrickCone e (S.brick y) q → BrickCone e (S.brick v) r →
      CellCone e ((S.place z).withH h) (p + q + r) e.guard →
      (p + q + r) none = 1 →
      ∃ i, F z i v ≠ 0 ∧ G i x y ≠ 0 ∧ CellCone e ((S.place i).withH h) (p + q)

open scoped Classical in
/-- Criterion for `F ∘ G = F' ∘ G'` in an action satisfying the square law. -/
def Square (F G F' G' : S.Table) : Prop :=
  ∀ z x v y, ∃ c, Vote e S F G z x v y c ∧ Vote e S F' G' z x y v c

end OAI.NumberTheory.EllipticRank.Housing
