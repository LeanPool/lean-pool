/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.DegDefs
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Canonical
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Convex

/-! # Growth, objective and finiteness of degree energy -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory

variable {L V : Type*} [RankLat L] (d : Deg L V)

/-- Degree laws for energy theory include regularity of top; not closedness. -/
structure EBase [Add V] [Zero V] [LE V] : Prop extends d.Law where
  top : d.Reg ⊤

/-- Closed hypograph. -/
def EClosed [TopologicalSpace V] [LE V] : Prop :=
  IsClosed {p : L × V | d.Reg p.1 ∧ p.2 ≤ d.deg p.1}

/-- Allowed simple flags. -/
abbrev FinReg (x : F L) : Prop := SimpleOn {a | d.Reg a} x

/-- One charge (coefficients in the degree space). -/
def charge [Add V] [SMul ℝ V] (y : F L) (a : V) : Deg L V :=
  d.plus (fun t => pair y (indic t) • a)

/-- Multiple charges. -/
def charges [AddCommMonoid V] [SMul ℝ V] {ι : Type*} [Fintype ι]
    (y : ι → F L) (a : ι → V) : Deg L V :=
  d.plus (fun t => ∑ i, pair (y i) (indic t) • a i)

/-- Extending by layers uses total masses. -/
def slab [Zero V] [Sub V] (x : F L) (t : ℝ) : V :=
  d.deg (cut x t) - if t ≤ 0 then d.deg ⊤ else 0

/-- General admissible flags. -/
structure Adm [NormedAddCommGroup V] (x : F L) : Prop where
  ae : ∀ᵐ t ∂volume, d.Reg (cut x t)
  integrable : Integrable (d.slab x)

/-- Degree on flags; used on admissible flags where the integral is defined. -/
def fd [NormedAddCommGroup V] [NormedSpace ℝ V] (x : F L) : V :=
  ∫ t, d.slab x t

/-- A linear growth bound: `d.fd x` is at most a constant times `size x` times `1`. -/
def Growth [NormedAddCommGroup V] [NormedSpace ℝ V] [One V] [LE V] : Prop :=
  ∃ c : ℝ, ∀ x : F L, d.FinReg x → d.fd x ≤ (c * size x) • (1 : V)

variable (d : Deg L ℝ)

/-- The flag degree of `x` minus half the square of its size. -/
def obj (x : F L) : ℝ :=
  d.fd x - size x ^ 2 / 2

/-- Energy. -/
def energy : EReal :=
  ⨆ x : F L, ⨆ _ : d.FinReg x, (d.obj x : EReal)

/-- The energy of `d` is not `⊤`. -/
def Small : Prop := d.energy ≠ ⊤

/-- Real energy, used under finiteness. -/
def s : ℝ := d.energy.toReal

/-- Score norm of optimizer, used under finiteness. -/
def sigma : ℝ := Real.sqrt (2 * d.s)

/-- Approximate-optimizer flag. Under `EBase` and `Small`, every maximizing
sequence of finite flags converges to this flag. Under closed hypograph (or
the matrix EI law with closed hypograph), it attains the maximum. -/
def opt : F L :=
  Classical.epsilon fun x =>
    size x = d.sigma ∧ ∀ y : F L, d.FinReg y → d.fd y ≤ pair x y

/-- Optimizer witness. -/
structure IsOpt (x : F L) : Prop where
  adm : d.Adm x
  eq : d.energy = (d.obj x : EReal)

end OAI.NumberTheory.BSD.RADCOM.Deg
