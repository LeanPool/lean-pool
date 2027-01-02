/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Menu.Usher
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Scenery
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Script

/-! # Encoding letters as lane vectors -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Scenery
variable (z : Scenery)
open NumberField

instance : Fintype z.L := Fintype.ofFinite _

/-- The type of functions from `Gal(z.K/ℚ)` to `z.L × z.L` matrices over `z.K`. -/
abbrev Col := Gal(z.K/ℚ) → Matrix z.L z.L z.K
/-- The type `Usher.Cols z.K z.L z.Pad`. -/
abbrev Cols := Usher.Cols z.K z.L z.Pad
/-- The type of rods `z.L → 𝓞 z.K`. -/
abbrev Rod := z.L → 𝓞 z.K
/-- The type `Usher.Letter z.K z.L z.Pad`. -/
abbrev Letter := Usher.Letter z.K z.L z.Pad
/-- The lane type `z.stage.D ⊕ z.stage.D`. -/
abbrev Lane := z.stage.D ⊕ z.stage.D

/-- The type of integer vectors `z.Rows → ℤ`. -/
abbrev Numeral := z.Rows → ℤ
/-- The type of integer vectors `z.Lane → ℤ`. -/
abbrev Line := z.Lane → ℤ

/-- Input and output pad positions. -/
abbrev Path := z.Pad ⊕ z.Pad

/-- The map sending a path and a row to a lane, using the left or right summand according to the
path. -/
def walk : z.Path → z.Rows → z.Lane
  | .inl j => fun i => .inl (j,i)
  | .inr j => fun i => .inr (j,i)

/-- The function on lanes obtained from a function `f` of paths and rows by reading the path and row
of a lane. -/
def spread {α : Type*} (f : z.Path → z.Rows → α) : z.Lane → α
  | .inl (j,i) => f (.inl j) i
  | .inr (j,i) => f (.inr j) i

@[simp] theorem spread_walk {α : Type*} (f : z.Path → z.Rows → α) (i j) :
    z.spread f (z.walk i j) = f i j := by cases i <;> rfl

theorem lane (a : z.Lane) : ∃ i j, a = z.walk i j := by
  cases a
  · exact ⟨.inl _,_,rfl⟩
  · exact ⟨.inr _,_,rfl⟩

/-- The function on paths equal to `x j` on a left path `.inl j`, to `y` on the right path `.inr 0`,
and to `0` on other right paths. -/
def format {α : Type*} [Zero α] (x : z.Pad → α) (y : α) : z.Path → α
  | .inl j => x j
  | .inr j => if j = 0 then y else 0

/-- The coordinate map `z.kit.coord z.L`. -/
abbrev encode := z.kit.coord z.L
/-- The inverse `z.encode.symm` of the coordinate map. -/
abbrev decode := z.encode.symm

/-- The additive map from lines to rods decoding the coordinates of a line along the path `p`. -/
def unpack (p : z.Path) : z.Line →+ z.Rod where
  toFun l := z.decode (fun i => l (z.walk p i))
  map_zero' := map_zero z.decode
  map_add' _ _ := map_add z.decode _ _

/-- The line obtained by encoding the formatted components of the letter `m` and spreading them over
the lanes. -/
def place (m : z.Letter) : z.Line :=
  z.spread (fun p => z.encode (z.format m.1 m.2 p))

@[simp] theorem place_walk (m : z.Letter) (p i) :
    z.place m (z.walk p i) = z.encode (z.format m.1 m.2 p) i :=
  z.spread_walk ..

@[simp] theorem unpack_place (m : z.Letter) (p) :
    z.unpack p (z.place m) = z.format m.1 m.2 p := by
  change z.decode _ = _
  simp_rw [place_walk]
  exact z.encode.symm_apply_apply _

/-- The additive map from lines to letters, unpacking the left paths `.inl j` and the right path
`.inr 0`. -/
def read : z.Line →+ z.Letter where
  toFun l := (fun j => z.unpack (.inl j) l, z.unpack (.inr 0) l)
  map_zero' := Prod.ext (funext fun _ => map_zero _) (map_zero _)
  map_add' _ _ := Prod.ext (funext fun _ => map_add _ _ _) (map_add _ _ _)

@[simp] theorem read_place (m : z.Letter) : z.read (z.place m) = m := by
  simp [read,format]

theorem place_injective : Function.Injective z.place :=
  Function.LeftInverse.injective z.read_place

end Scenery
end OAI.NumberTheory.EllipticRank.Casting
