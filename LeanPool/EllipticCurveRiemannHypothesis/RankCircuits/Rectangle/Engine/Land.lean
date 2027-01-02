/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Engine.Atlas
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Probe.Crate
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Lattice families over chips and their internal forms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

/-- A choice at every chip of a lattice of `I`-indexed vectors. -/
@[reducible] def Land (I : Type) := ∀ c : A.Chip, c.P.Rack I

/-- The lattice family equal at every chip to `lanes I c.P.O`, built from the integral lattice. -/
def earth (I) : A.Land I := fun c => lanes I c.P.O

/-- The lattice family equal at every chip to `lanes I` of the crate lattice with exponents `c.D.k`
and `c.D.d`. -/
def sea (I) : A.Land I := fun c => lanes I (c.P.crate c.D.k c.D.d)

-- use regular def wrappers for the elementary ops, reducing normalization
variable {A} {I : Type} {c : A.Chip}
/-- The type of `I`-indexed vectors over the local field of the chip `c`. -/
@[reducible] def Chip.Vec (c : A.Chip) (I : Type) := I → c.P.F
/-- The inclusion order on lattice families. -/
@[reducible] def landLe (X Y : A.Land I) := X ≤ Y
/-- The infimum of two lattice families. -/
@[reducible] def landInf (X Y : A.Land I) : A.Land I := X ⊓ Y
/-- The supremum of two lattice families. -/
@[reducible] def landSup (X Y : A.Land I) : A.Land I := X ⊔ Y
/-- Membership of the vector `x` in the lattice of `X` at the chip `c`. -/
@[reducible] def landHas (X : A.Land I) (x : c.Vec I) := x ∈ X c
/-- The sum of two vectors over a chip. -/
@[reducible] def vecAdd (x y : c.Vec I) : c.Vec I := x+y
/-- The difference of two vectors over a chip. -/
@[reducible] def vecSub (x y : c.Vec I) : c.Vec I := x-y
/-- The negation of a vector over a chip. -/
@[reducible] def vecNeg (x : c.Vec I) : c.Vec I := -x
/-- The zero vector over a chip. -/
@[reducible] def vecZero : c.Vec I := 0
end Atlas

namespace Params
variable (z : Params) {p : HPrime}

variable {I : NSA.Obj.{0}}

/-- Chips. -/
abbrev Cell (p : HPrime) := (z.chip p).El

/-- The internal object of lattice families indexed by `I` at the prime `p`. -/
@[internal] def parcel (p : HPrime) (I : NSA.Obj.{0}) := ★[A := z.atlas p](A.Land I)

/-- Family of T-submodules in F^I (fractional lane lattices). -/
abbrev Land (p : HPrime) (I : NSA.Obj.{0}) := (z.parcel p I).El

/-- The internal type of `I`-indexed vectors over the cell `c`. -/
@[internal] def vec (c : z.Cell p) (I : NSA.Obj.{0}) := ★(c.Vec I)

/-- The internal lattice family `A.sea I`, built from the crate lattices of the panes. -/
@[internal] def sea : z.Land p I := ★[A := z.atlas p](A.sea I)

/-- The internal lattice family built from the integral lattice at every cell. -/
@[internal] def earth : z.Land p I := ★[A := z.atlas p](A.earth I)

variable {z} {c : z.Cell p}

-- NOTE can't infer c as Membership output; use named `.Has`.
instance : LE (z.Land p I) := ⟨fun X Y => ★(Atlas.landLe X Y)⟩
instance : Min (z.Land p I) := ⟨fun X Y => ★(Atlas.landInf X Y)⟩
instance : Max (z.Land p I) := ⟨fun X Y => ★(Atlas.landSup X Y)⟩

instance : Lattice (z.Land p I) where
  sup := max
  inf := min
  le_refl := by standardize; exact le_refl
  le_trans := by standardize; exact fun _ _ _ => le_trans
  le_antisymm := by standardize; exact fun _ _ => le_antisymm
  inf_le_left := by standardize; exact fun _ _ => inf_le_left
  inf_le_right := by standardize; exact fun _ _ => inf_le_right
  le_inf := by standardize; exact fun _ _ _ => le_inf
  le_sup_left := by standardize; exact fun _ _ => le_sup_left
  le_sup_right := by standardize; exact fun _ _ => le_sup_right
  sup_le := by standardize; exact fun _ _ _ => sup_le

instance : IsModularLattice (z.Land p I) where
  sup_inf_le_assoc_of_le := by
    standardize
    intro _ y _ h c
    exact IsModularLattice.sup_inf_le_assoc_of_le (y c) (h c)

instance : Zero (z.vec c I) := ⟨★(Atlas.vecZero)⟩
instance : Add (z.vec c I) := ⟨fun x y => ★(Atlas.vecAdd x y)⟩
instance : Sub (z.vec c I) := ⟨fun x y => ★(Atlas.vecSub x y)⟩
instance : Neg (z.vec c I) := ⟨fun x => ★(Atlas.vecNeg x)⟩

instance : AddCommGroup (z.vec c I) where
  add_zero := by standardize; exact add_zero
  zero_add := by standardize; exact zero_add
  add_assoc := by standardize; exact add_assoc
  add_comm := by standardize; exact add_comm
  neg_add_cancel := by standardize; exact neg_add_cancel
  sub_eq_add_neg := by standardize; exact sub_eq_add_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

namespace Land
variable {X Y : z.Land p I} {x y : z.vec c I}

/-- Membership of the vector `x` in the lattice of `X` at the cell `c`. -/
@[internal] def Holds (X : z.Land p I) (x : z.vec c I) := ★(Atlas.landHas X x)

end Land
end Params

/-- `x ∈ₗ X` is notation for `Params.Land.Holds X x`, membership of `x` in the lattice of `X` at its
cell. -/
scoped notation:50 x:51 " ∈ₗ " X:51 => Params.Land.Holds X x

namespace Params.Land
variable {z : Params} {p : HPrime} {c : z.Cell p} {I : NSA.Obj.{0}}
    {X Y : z.Land p I} {x y : z.vec c I}

lemma le_iff : X ≤ Y ↔ ∀ ⦃c : z.Cell p⦄ ⦃x : z.vec c I⦄, x ∈ₗ X → x ∈ₗ Y := by
  standardize; rfl

lemma Holds.mono (h : x ∈ₗ X) (le : X ≤ Y) : x ∈ₗ Y := le_iff.mp le h

lemma Holds.add (h : x ∈ₗ X) (k : y ∈ₗ X) : x+y ∈ₗ X := by
  standardize with h k; exact add_mem h k

lemma Holds.sub (h : x ∈ₗ X) (k : y ∈ₗ X) : x-y ∈ₗ X := by
  standardize with h k; exact sub_mem h k

@[simp] lemma holds_zero : (0 : z.vec c I) ∈ₗ X := by standardize; exact zero_mem _

@[simp] lemma holds_inf : x ∈ₗ X ⊓ Y ↔ x ∈ₗ X ∧ x ∈ₗ Y := by standardize; rfl

lemma holds_sup : x ∈ₗ X ⊔ Y ↔ ∃ y z, y ∈ₗ X ∧ z ∈ₗ Y ∧ y + z = x := by
  standardize; simp only [exists_and_left]; exact (@Submodule.mem_sup _ _ _ _ _ x (X c) (Y c))

lemma sea_earth : (z.sea : z.Land p I) ≤ z.earth := by
  standardize; exact fun _ => lanes_mono _ (crate_O ..)

end Params.Land
end OAI.NumberTheory.RankCircuits.Square
