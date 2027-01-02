/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.DegDefs

/-! # Pressure functionals with penalties -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

/-- A family of penalties, each a weight and a target element. -/
@[ext] structure Pens (ι : Type*) (L : Type*) where
  /-- The weight of each penalty. -/
  w : ι → ℝ
  /-- The target element of each penalty. -/
  tgt : ι → L

namespace Pens

variable {ι κ L M : Type*}

/-- The empty family of penalties. -/
def empty : Pens Empty L := ⟨Empty.elim, Empty.elim⟩

/-- The single penalty with weight `w` and target `x`. -/
def single (w : ℝ) (x : L) : Pens Unit L := ⟨fun _ ↦ w, fun _ ↦ x⟩

variable (p : Pens ι L)

/-- All penalty weights are nonnegative. -/
def Nonneg : Prop := ∀ i, 0 ≤ p.w i

/-- The penalties with targets mapped through `f`. -/
def map (f : L → M) : Pens ι M := ⟨p.w, f ∘ p.tgt⟩

/-- The penalties with all weights multiplied by `c`. -/
def scale (c : ℝ) : Pens ι L := ⟨fun i ↦ c * p.w i, p.tgt⟩

/-- The penalties reindexed along `f`. -/
def reindex (f : κ → ι) : Pens κ L := ⟨p.w ∘ f, p.tgt ∘ f⟩

/-- The union of two penalty families, indexed by the sum type. -/
def append (q : Pens κ L) : Pens (ι ⊕ κ) L :=
  ⟨Sum.elim p.w q.w, Sum.elim p.tgt q.tgt⟩

/-- The penalty family with one extra penalty of weight `w` and target `x`. -/
def push (w : ℝ) (x : L) : Pens (ι ⊕ Unit) L := p.append (single w x)

/-- Total penalty weight. -/
def mass [Fintype ι] : ℝ := ∑ i, p.w i

/-- The total loss `∑ i, w i * (len x - len (x ⊓ tgt i))`. -/
def loss [Fintype ι] [Min L] [Len L] (x : L) : ℝ :=
  ∑ i, p.w i * (len x - len (x ⊓ p.tgt i))

instance [TopologicalSpace L] : TopologicalSpace (Pens ι L) :=
  TopologicalSpace.induced (fun p ↦ (p.w, p.tgt)) inferInstance

end Pens

namespace Deg

variable {L ι : Type*} (D : Deg L ℝ)

/-- Upper semicontinuity only required relative to the regular domain.
Useful for scalar reading of matrix degrees at singular tests. -/
structure Weak [Lattice L] [OrderBot L] [TopologicalSpace L] : Prop
    extends D.Law where
  usc : UpperSemicontinuousOn D.deg {x | D.Reg x}
  bdd : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C
  host : ∃ h : L, ∀ ⦃x⦄, D.Reg x → x ≤ h

variable [Min L] [Len L]

section
variable [Fintype ι] (p : Pens ι L)

/-- The degree data with the penalty loss subtracted from the degree. -/
def penalize : Deg L ℝ where
  Reg := D.Reg
  deg x := D.deg x - p.loss x

/-- The penalized objective `deg x + t * len x - loss x`. -/
def pObj (t : ℝ) (x : L) : ℝ := D.deg x + t * len x - p.loss x

/-- The penalized pressure at `t`: the value `H (-t)` of the penalized degree data. -/
def P (t : ℝ) : ℝ := (D.penalize p).H (-t)

/-- `x` is regular and attains the penalized pressure at `t`. -/
def POpt (t : ℝ) (x : L) : Prop := D.Reg x ∧ D.pObj p t x = D.P p t

/-- The element `hi (-t)` of the penalized degree data. -/
def PHi [Nonempty L] (t : ℝ) : L := (D.penalize p).hi (-t)

/-- The element `lo (-t)` of the penalized degree data. -/
def PLo [Nonempty L] (t : ℝ) : L := (D.penalize p).lo (-t)

/-- The penalized objective with extra penalties of weight `R` towards `a` and `b`, shifted by `R *
len a`. -/
def clampedObj (t : ℝ) (a b : L) (R : ℝ) (x : L) : ℝ :=
  D.pObj ((p.push R a).push R b) (t + R) x - R * len a

/-- The pressure clamped to the interval from `a` to `b` with penalty weight `R`. -/
def clamped (t : ℝ) (a b : L) (R : ℝ) : ℝ :=
  D.P ((p.push R a).push R b) (t + R) - R * len a

end

/-- `t * len x` minus the pressure at `t` with a single penalty of weight `t + s` towards `x`. -/
def pinCost (x : L) (t s : ℝ) : ℝ :=
  t * len x - D.P (.single (t + s) x) t

end Deg
end OAI.NumberTheory.BSD.RADCOM
