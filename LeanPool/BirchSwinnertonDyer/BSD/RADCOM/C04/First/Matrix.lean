/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Tape.Base
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.NF
public import LeanPool.EllipticCurveModularity.RankCircuits.Place

/-!
# Internal matrices and row spaces

Coefficients taken in KB to match EC geometry. Use explicit eventual comparisons
`∀ᶠ i in limFilter, ...` on such objects (indices are dependent).
`IMat d e` has d rows, e columns; sends row vectors d to row vectors e.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Filter OAI.NumberTheory.RankCircuits Tape

variable {M : WeightPlan}

/-- Internal matrix. -/
abbrev IMat (d e : Dim M) := ∀ i, Matrix (d.idx i) (e.idx i) KB

/-- Internal row space. -/
abbrev Row (d : Dim M) := ∀ i, Submodule KB (d.idx i → KB)

variable {d e f : Dim M}

namespace IMat
variable (K : NF) (a : ℝ)

/-- Componentwise product of internal matrices. -/
def mul (A : IMat d e) (B : IMat e f) : IMat d f := fun i => A i * B i

open scoped Classical in
/-- The internal identity matrix of dimension `d`. -/
def one (d : Dim M) : IMat d d := fun _ => 1

/-- The internal diagonal matrix with scalar `r i` in component `i`. -/
def scalar (d : Dim M) (r : ℕ → KB) : IMat d d := fun i => r i • one d i

/-- The internal row space spanned over `KB` by the rows of `A`. -/
def row (A : IMat d e) : Row e := fun i => Submodule.span KB (Set.range (A i).row)

/-- Full column rank (surjective on rows). -/
def Full (A : IMat d e) : Prop := ∀ᶠ i in limFilter, A.row i = ⊤

variable (A : IMat d e)

/-- Eventually all entries of the matrix lie in the field `K`. -/
def Over : Prop := ∀ᶠ i in limFilter, ∀ j k, A i j k ∈ K

/-- p-integral over K. -/
structure IntegralAt (p : Nat.Primes) : Prop where
  over : A.Over K
  local_le : ∀ᶠ i in limFilter, ∀ (v : FinEmb KB p) j k, ‖v (A i j k)‖ ≤ 1

/-- Integral over K. -/
structure Integral : Prop where
  over : A.Over K
  integ : ∀ᶠ i in limFilter, ∀ j k, IsIntegral ℤ (A i j k)

/-- For every `ε > 0`, eventually all archimedean absolute values of entries are at most `exp (n i *
(a + ε))`. -/
def ArchBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in limFilter,
    ∀ (σ : Arch KB) j k, ‖σ (A i j k)‖ ≤ Real.exp (n i * (a + ε))

/-- An integral internal matrix over `K` with archimedean bound `a`. -/
structure Small : Prop extends Integral K A where
  bound : A.ArchBound a

end IMat

namespace Row

/-- The componentwise image of the row space `S` under right multiplication by `A`. -/
def image (S : Row d) (A : IMat d e) : Row e :=
  fun i => (S i).map (A i).vecMulLinear

/-- Dimension in `M` units. -/
def ratio (S : Row d) : ℝ :=
  limFilter.limUnder fun i => (Module.finrank KB (S i) : ℝ) / M.val i

/-- A row space spanned by a small matrix. -/
def Good (S : Row d) (K : NF) : Prop :=
  ∃ (e : Dim M) (A : IMat e d) (a : ℝ), A.Small K a ∧ ∀ᶠ i in limFilter, A.row i = S i
end Row

/-- A portrait: good spaces decreasing with age in `(0,h]`. -/
structure Portrait (K : NF) (h : ℝ) (S : ℝ → Row d) : Prop where
  good {u} : u ∈ Set.Ioc 0 h → (S u).Good K
  anti {u v} : 0 < u → u ≤ v → v ≤ h → ∀ᶠ i in limFilter, S v i ≤ S u i

end OAI.NumberTheory.BSD.RADCOM.First
