/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Stencil
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Packet
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HGridArray

/-! # Rods, cords and tone spaces -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA EC

namespace Igneous

namespace Rack

variable {E : Env} {r : Rack} {j : EC.Job E}

/-- The tone space of a rack and job: tiles paired with registries. -/
abbrev ToneSpace (r : Rack) (j : EC.Job E) := r.Tile × r.Registry j

/-- The rods of a rack and job: grid-valued functions on tone space. -/
abbrev Rod (r : Rack) (j : EC.Job E) := r.ToneSpace j → Grid j.d

/-- The columns: integer functions of tiles and columns. -/
abbrev Cols (r : Rack) := r.Tile → r.Col → ℤ

/-- The cords: integer functions of tiles and axes. -/
abbrev Cord (r : Rack) := r.Tile → r.Axis → ℤ

open Classical in
/-- The cord that equals `v b` on row `a` and zero elsewhere. -/
def insertCord (a : r.Row) (v : r.Cols) : r.Cord :=
  fun b x => if x.1 = a then v b x.2 else 0

/-- The rod recalled by a cord `v`: `∑ i, v x.1 i • x.2 i`. -/
def recalled (v : r.Cord) : r.Rod j :=
  fun x => ∑ i, v x.1 i • x.2 i

/-- The rod of a single row `a` with columns `v`. -/
def oneRow (a : r.Row) (v : r.Cols) : r.Rod j :=
  recalled (insertCord a v)

theorem oneRow_apply (a : r.Row) (v : r.Cols) (x : r.ToneSpace j) :
    oneRow a v x = ∑ i, v x.1 i • x.2 (a, i) := by
  classical
  rw [oneRow, recalled, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [insertCord,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Spatial shift vector. -/
def strikeCord (v : r.Cord) (z : Grid j.d) (b : r.Tile) : r.Registry j :=
  fun i => v b i • z

end Rack

/-- The internal tone space: tiles and registries. -/
abbrev ToneSpace (E : Env) := Tile ×ᵢ Registry E

end Igneous

namespace Harp

open Igneous

-- Two-index vectors (e.g. `Cols` row co-vectors and `Cord` all)
section
variable {I J : Obj} {R S : Type}
/-- The zero two-index internal array with values in `R`. -/
scoped instance [Zero R] : Zero (I ⟶ᵢ J ⟶ᵢ fixed R) := ⟨★(0)⟩
/-- Pointwise addition of two-index internal arrays with values in `R`. -/
scoped instance [Add R] : Add (I ⟶ᵢ J ⟶ᵢ fixed R) := ⟨fun x y => ★(x+y)⟩
/-- Pointwise subtraction of two-index internal arrays with values in `R`. -/
scoped instance [Sub R] : Sub (I ⟶ᵢ J ⟶ᵢ fixed R) := ⟨fun x y => ★(x-y)⟩
/-- Pointwise negation of two-index internal arrays with values in `R`. -/
scoped instance [Neg R] : Neg (I ⟶ᵢ J ⟶ᵢ fixed R) := ⟨fun x => ★(-x)⟩
/-- Scalar multiplication of two-index internal arrays by internal elements of `S`. -/
scoped instance [SMul S R] : SMul (Hy S) (I ⟶ᵢ J ⟶ᵢ fixed R) := ⟨fun a x => ★(a • x)⟩
end

/-- The internal rods: maps from tone space to the grid. -/
abbrev Rod (E : Env) := ToneSpace E ⟶ᵢ GridM E

/-- The internal cords: integer-valued maps on tiles and axes. -/
abbrev Cord := Tile ⟶ᵢ Axis ⟶ᵢ ℤˢ

variable (E : Env)

/-- The internal rod recalled by a cord. -/
@[internal] def recalled (v : Cord) : Rod E :=
  ★(Rack.recalled v)

/-- The internal cord inserting the columns `v` at the row `r`. -/
@[internal] def insertCord (r : Row) (v : Cols) : Cord :=
  ★(Rack.insertCord r v)

/-- The internal rod of a single row `r` with columns `v`. -/
@[internal] def oneRow (r : Row) (v : Cols) : Rod E :=
  recalled E (insertCord r v)

/-- The rod of the row `r` with the vector of a stencil. -/
@[internal] def Stencil.rod (r : Row) (s : Stencil) : Rod E :=
  oneRow E r (Stencil.vec s)

/-- The internal peg rod at row `r` and column `i`, reading the registry at `(r, i)`. -/
@[internal] def peg (r : Row) (i : Col) : Rod E :=
  ★(fun x => x.2 (r,i))

/-- The internal registry struck by a cord on the grid point `z`. -/
@[internal] def strikeCord {E : Env} (v : Cord) (z : GridM E) : Tile ⟶ᵢ Registry E :=
  ★(Rack.strikeCord v z)

theorem strikeCord_apply {E : Env} (v : Cord) (z : GridM E) (b i) :
    strikeCord v z b i = v b i • z := by standardize; rfl

@[simp] theorem recall_zero : recalled E 0 = 0 := by
  standardize; funext; simp only [Rack.recalled,Pi.zero_apply,zero_smul,Finset.sum_const_zero]

theorem recall_add (v w : Cord) :
    recalled E (v+w) = recalled E v + recalled E w := by
  standardize; funext; simp only [Rack.recalled,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem recall_smul (a : ℤˢ) (v : Cord) : recalled E (a • v) = a • recalled E v := by
  standardize; funext; simp only [Rack.recalled,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

@[simp] theorem Stencil.axis_rod (r : Row) (i : Col) :
    rod E r (axis i) = peg E r i := by
  standardize
  funext x
  change Rack.oneRow _ _ x = _
  simp only [Rack.oneRow_apply,Pi.single_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end Harp
end OAI.NumberTheory.RankCircuits
