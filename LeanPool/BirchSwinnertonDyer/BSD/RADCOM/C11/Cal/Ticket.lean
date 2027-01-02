/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Cal.Dummy
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Guard
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Cal.Market.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Degree.Defs

/-!
# Tickets for calibration

`Desk`: primary Raw plus WordGrid, with a spare coordinate (dummy).
For section degree we ignore the dummy.

`Ticket`: two planes on a desk, an atlas and a chain; hence two
families of scalar degrees (`h`, `d`) parametrized by `Axis`, and
Euler numbers `e` from the primary degree.
Its `lot` reports the means on grades.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Sheet Filter
open scoped Topology

/-- Calibration data on an object: raw data and a word grid with an index selection and a spare
coordinate. -/
structure Desk (C : Sheet) [C.Tensor] [C.Linear KB] where
  /-- The underlying object of the desk, carrying the raw data and word grid. -/
  W : C.Ob
  /-- The index type of the raw data `r` and of the columns `QCol σ`. -/
  σ : Type
  /-- The index type of the word grid, receiving the selection from `I`. -/
  J : Type
  /-- The index type of the atlas and of the coordinates targeted by `Y`. -/
  I : Type
  /-- The label type indexing the word grid and the atlas. -/
  Λ : Type
  [finiteσ : Fintype σ]
  [decσ : DecidableEq σ]
  [finiteI : Fintype I]
  [decI : DecidableEq I]
  [finiteΛ : Fintype Λ]
  [decΛ : DecidableEq Λ]
  [finiteJ : Fintype J]
  [decJ : DecidableEq J]
  /-- The primary raw data on `W`, indexed by `σ`. -/
  r : Raw W σ
  /-- The word grid on `W` with site indices `J` and labels `Λ`. -/
  grid : WordGrid W J Λ
  /-- The selection of indices from `I` inside `J`. -/
  sel : Grid.Selection I J
  /-- The spare coordinate in `J`. -/
  spare : J

variable {C : Sheet} [C.Tensor] [C.Linear KB]

namespace Desk
attribute [instance] finiteσ decσ finiteI decI finiteΛ decΛ finiteJ decJ

variable (D : Desk C)

/-- The letter grid of the desk restricted along its selection. -/
def g := D.grid.letter.select D.sel

variable [C.Rectangle] [C.Length] [C.Complete]

/-- Validity of a desk: valid raw data and grid, the guard holds, the spare coordinate is spare and
the grid is integral. -/
structure Valid (β : Beta) (G : Guard C) : Prop where
  raw : D.r.Valid β
  guard : G.Holds D.r
  grid : D.grid.Valid
  spare : D.sel.Spare D.spare
  integral : D.grid.Integral D.r.words

end Desk

/-- Probing data on a desk: an atlas, two linear maps from axes and a filtration chain. -/
structure Ticket (D : Desk C) where
  /-- The atlas of lines and integer matrices indexed by `D.I` and `D.Λ`. -/
  atlas : Atlas D.I D.Λ
  /-- The linear map sending an axis vector to quaternionic columns over `D.σ`. -/
  X : Axis →ₗ[ℝ] QCol D.σ
  /-- The linear map sending an axis vector to real coordinates indexed by `D.I`. -/
  Y : Axis →ₗ[ℝ] (D.I → ℝ)
  /-- The filtration chain on the lattice of `D.W`. -/
  c : FChain D.W.Lat

/-- The axis has integer coordinates. -/
def Whole (y : Axis) : Prop := ∀ j, ∃ z : ℤ, y j = z

variable {D : Desk C} [C.Length] [C.Complete]

namespace Ticket
variable (p : Ticket D)

/-- The primary degree of the ticket at the axis `x`, from the letter chart of the columns `p.X x`.
-/
def h (x) := (D.r.words.letter (p.X x)).single

/-- The degree data of the selected letter grid on the ticket's atlas. -/
abbrev sec := D.g.dLat p.atlas

/-- The square form of the vector `p.Y y`. -/
def test (y) := (1 : Beta).sq (p.Y y)

/-- The section degree at `y`: the test of the section data against the square form. -/
def d (y) := p.sec.test (p.test y)

/-- The pairing given by the raw data on the covariances of the columns at `x` and `y`. -/
def e (x y) := D.r.e (p.X x).cov (p.X y).cov

/-- The lot of the ticket: chain indices weighted by mass, with the means of the two degree families
as variables. -/
def lot : Lot where
  ι := p.c.ι
  w := p.c.mass
  g i x := (cond i (p.d x) (p.h x)).means p.c

/-- The value `withinV` of the primary degree at `x` on the chain. -/
def vh (x) := (p.h x).withinV p.c

/-- The value `withinV` of the section degree at `y` on the chain. -/
def vd (y) := (p.d y).withinV p.c

/-- Validity of a ticket: strict regular chain, flat test forms and rational values on integral
axes. -/
structure Valid : Prop where
  strict : p.c.Strict
  h (x) : (p.h x).ChainReg p.c
  d : p.sec.ChainReg p.c
  flat (y l) : (p.test y).dot (p.atlas.cost l) = 0
  rational (y) (hy : Whole y) (i) : ∃ z : ℚ, p.Y y i = z

/-- The endomorphism preserves every lower and upper piece of the chain. -/
def Stable (f : D.W.End) : Prop :=
  ∀ a, f.arr.map (p.c.lo a) ≤ p.c.lo a ∧ f.arr.map (p.c.hi a) ≤ p.c.hi a

/-- The ticket chain is stable under the spare-coordinate multiplication and shift operators. -/
structure Ready : Prop where
  touch (f) : p.Stable (D.grid.letter.touch D.spare f)
  move (t) : p.Stable (D.grid.letter.move D.spare t)

end Ticket

/-- Squared polarization of a two-point moment. -/
def polar {X : Type*} [Add X] [Sub X] (f : X → X → ℝ) (x y : X) : ℝ :=
  (f (x+y) (x+y) - f (x+y) (x-y) - f (x-y) (x+y) + f (x-y) (x-y)) / 16

/-- The Gram entry of variable `i` at `(x, y)` minus `k` times its polarization. -/
def Lot.corr (l : Lot) (k : ℝ) (i) (x y : Axis) :=
  l.gram i i x y - k * polar (l.gram i i) x y

/-- The defect of a ticket: a corrected section Gram term if `i` is true, else the primary energy
minus its correction. -/
def Ticket.defect (p : Ticket D) (β : Beta) (i : Bool) (x y : Axis) : ℝ :=
  cond i (-(p.lot.corr 1 true x y)) (p.e x y - p.lot.corr β false x y)

/-- Target right after stopping. -/
structure Calibrated [C.Rectangle] (β : Beta) (G : Guard C) (f : Filter ℕ) (K : ℕ)
    (D : ℕ → Desk C) (p : ∀ n, Ticket (D n)) : Prop where
  desk (n) : (D n).Valid β G
  valid (n) : (p n).Valid
  lot (n) : (p n).lot.Valid
  ready (n) : (p n).Ready
  defect (i x y) : Tendsto (fun n => (p n).defect β i x y) f (𝓝 0)
  mix (x y) :
    Tendsto (fun n => (p n).lot.gram false true x y) f (𝓝 (β.val⁻¹ * (x ⬝ᵥ y)^2))
  finite (n x) : (p n).vh x ≠ ⊤
  vh (x) : Tendsto (fun n => (p n).vh x) f (𝓝 0)
  vd (y) : Whole y → Tendsto (fun n => (p n).vd y) f (𝓝 0)
  fourth (r) : ∃ C, ∀ᶠ n in f, (p n).lot.fourth (test r) ≤ C
  cube (n r i) : |(p n).lot.c r i| ≤ K
  corners (r) : Tendsto (fun n => (p n).lot.avg fun i => (K - |(p n).lot.c r i|)^2) f (𝓝 0)

end OAI.NumberTheory.BSD.RADCOM.C11.CAL
