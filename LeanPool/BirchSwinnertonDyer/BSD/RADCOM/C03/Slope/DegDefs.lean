/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.LawDefs
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Rank

/-! # Degree functions with regularity predicates on lattices -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set OAI.NumberTheory.HeckeWeil.AR

/-- A degree function on `L` with values in `V`, together with a regularity predicate. -/
structure Deg (L : Type*) (V : Type*) where
  /-- The regularity predicate on elements of `L`. -/
  Reg : L → Prop
  /-- The degree function from `L` to `V`. -/
  deg : L → V

namespace Deg

variable {L M V : Type*}

section
variable (D : Deg L V)

/-- Pulls back a degree structure along `g : M → L`. -/
def comap (g : M → L) : Deg M V where
  Reg x := D.Reg (g x)
  deg x := D.deg (g x)

/-- Adds the function `f` to the degree, keeping regularity. -/
def plus [Add V] (f : L → V) : Deg L V where
  Reg := D.Reg
  deg x := D.deg x + f x

/-- Restricts regularity to elements also satisfying `p`. -/
def restrict (p : L → Prop) : Deg L V where
  Reg x := D.Reg x ∧ p x
  deg := D.deg

/-- Applies `f` to the degree values. -/
def map {W : Type*} (f : V → W) : Deg L W where
  Reg := D.Reg
  deg x := f (D.deg x)

/-- The degree on the interval `[x, y]`, measured relative to `deg x`. -/
def interval [Preorder L] [Sub V] (x y : L) : Deg (Icc x y) V where
  Reg z := D.Reg z
  deg z := D.deg z - D.deg x

/-- The degree structure with degree `f` and every element regular. -/
def ofFun (f : L → V) : Deg L V where
  Reg _ := True
  deg := f

instance [Zero V] : Zero (Deg L V) := ⟨ofFun (fun _ ↦ 0)⟩

instance [Add V] : Add (Deg L V) :=
  ⟨fun D E ↦ ⟨fun x ↦ D.Reg x ∧ E.Reg x, fun x ↦ D.deg x + E.deg x⟩⟩

open Classical in
/-- The degree of `x` if regular, and bottom otherwise. -/
def edeg (x : L) : WithBot V := if D.Reg x then ↑(D.deg x) else ⊥

/-- The two degree structures have the same regular elements and agree there. -/
structure Same (E : Deg L V) : Prop where
  iff (x) : D.Reg x ↔ E.Reg x
  eq {x} : D.Reg x → D.deg x = E.deg x

/-- Regular elements are closed under sup, inf and bottom, with zero degree at bottom and
supermodularity. -/
structure Law [Max L] [Min L] [Bot L] [Add V] [Zero V] [LE V] : Prop where
  sup {x y} : D.Reg x → D.Reg y → D.Reg (x ⊔ y)
  inf {x y} : D.Reg x → D.Reg y → D.Reg (x ⊓ y)
  bot : D.Reg ⊥
  deg_bot : D.deg ⊥ = 0
  supermod {x y} : D.Reg x → D.Reg y →
    D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y)

end

variable (D : Deg L ℝ)

section
variable [Lattice L] [OrderBot L] [TopologicalSpace L]

/-- A lawful degree with closed hypograph, bounded above on regular elements, which have a common
upper bound. -/
structure Good : Prop extends D.Law where
  closed : IsClosed {p : L × ℝ | D.Reg p.1 ∧ p.2 ≤ D.deg p.1}
  bdd : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C
  host : ∃ x, ∀ ⦃y⦄, D.Reg y → y ≤ x := by exact ⟨⊤, fun _ _ ↦ le_top⟩

/-- A good degree for which `x` is the largest regular element. -/
structure FullOn (x : L) : Prop extends D.Good where
  top : D.Reg x
  le {y} : D.Reg y → y ≤ x := by intros; exact le_top

/-- A good degree whose largest regular element is the top. -/
abbrev Full [OrderTop L] : Prop := D.FullOn ⊤

end

/-- Same regular elements, with the degree increment between `l` and `u` times the length increment.
-/
structure Increment [LE L] [Len L] (E : Deg L ℝ) (l u : ℝ) : Prop where
  iff (x) : D.Reg x ↔ E.Reg x
  lower {x y} : D.Reg x → D.Reg y → x ≤ y →
    l * (len y - len x) ≤ E.deg y - D.deg y - (E.deg x - D.deg x)
  upper {x y} : D.Reg x → D.Reg y → x ≤ y →
    E.deg y - D.deg y - (E.deg x - D.deg x) ≤ u * (len y - len x)

variable [Len L]

/-- Adds `c * len x` to the degree. -/
def shift (c : ℝ) : Deg L ℝ := D.plus fun x ↦ c * len x

/-- The score `deg x - t * len x`. -/
def score (t : ℝ) (x : L) : ℝ := D.deg x - t * len x

/-- Supremum of the scores at strike `t` over regular elements. -/
def H (t : ℝ) : ℝ := sSup (D.score t '' {x | D.Reg x})

/-- `x` is regular and attains the supremum score at strike `t`. -/
def Opt (t : ℝ) (x : L) : Prop := D.Reg x ∧ D.score t x = D.H t

/-- Slope law, valid under `D.Full`. -/
def slope : SLaw := Classical.epsilon (fun σ ↦ σ.call = D.H)

variable [Nonempty L]

/-- Largest optimizer (slope ≥ t), valid under `D.Good`. -/
def hi (t : ℝ) : L :=
  Classical.epsilon (fun x ↦ D.Opt t x ∧ ∀ y, D.Opt t y → len y ≤ len x)

/-- Least optimizer (slope > t), valid under `D.Good`. -/
def lo (t : ℝ) : L :=
  Classical.epsilon (fun x ↦ D.Opt t x ∧ ∀ y, D.Opt t y → len x ≤ len y)

end Deg
end OAI.NumberTheory.BSD.RADCOM
