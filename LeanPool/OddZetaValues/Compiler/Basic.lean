/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Matrix.Mul

/-!
# Polynomial sensor compiler: basic vocabulary

This directory is the elementary polynomial bridge to the sensor principle:
abstract versions/variants of paper 1 §L.4 (good operation) and §L.5
(terminal operation), shared across applications. This file does not
mention the arithmetic obstruction yet.

The state is split into *sectors* (labels, sheets, jet/mode indices,
etc.) and polynomial variables. We work backwards, since ideal actions
are polynomial substitutions, so we specify what an output evaluation
reads from the input. This agrees with `Tensor.Sensor.Gate`'s matrix
orientation. We say a row "plays" the row it reads.

Interpolation and terminal covers are tested on ordinary *point*
samples. This makes some packing issues invisible in the interface.
For example the terminal criterion will only ask that the points lie
on a union of few low-dimensional affine planes. A priori this may
seem too weak if the points are too scattered for packing cells;
our proof uses permanent idle copies and degeneration.

Logs in this directory are natural.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix

/-! ## Samples -/

namespace Samples

/-- Can recover evaluation at any requested point via bounded weights.
The `card B * d` growth (rather than `d`) is convenient for Cartesian
interpolation. -/
def Resolves {B S : Type} [Fintype B] [Fintype S]
    (d : ℕ) (h : ℝ) (W : S → B → ℂ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ z : B → ℂ, (∀ b, ‖z b‖ ≤ Real.exp t) →
    ∃ a : S → ℂ,
      (∑ i, ‖a i‖) ≤ Real.exp (h + Fintype.card B * (d : ℝ) * t) ∧
      ∀ p : MvPolynomial B ℂ, p.totalDegree ≤ d →
        MvPolynomial.eval z p = ∑ i, a i * MvPolynomial.eval (W i) p

/-- Cover samples by a bounded number of affine images.
`g` is a real upper bound on their number. -/
def Covered {B S : Type} (d : ℕ) (g : ℝ) (W : S → B → ℂ) : Prop :=
  ∃ G : Type, ∃ _ : Fintype G, (Fintype.card G : ℝ) ≤ g ∧
    ∃ (M : G → Matrix B (Fin d) ℂ) (c : G → B → ℂ),
      ∀ i, ∃ (j : G) (z : Fin d → ℂ), W i = M j *ᵥ z + c j

end Samples

/-! ## Terminal path expansions -/

section Expansion

variable {S B V U : Type} {W : S → B → ℂ}

/--
A finite sum of terms: an arbitrary matrix on sectors `S`, times a
polynomial kernel indexed by `V` (output) and `U` (input). The kernel
depends only on a point `W` attached to each sector. Sector matrix is
block-diagonal along the fibers of `W`.

A tag can for instance record paths and carries. `U` and `V` include
both polynomial state indices and memory indices.
-/
structure Expansion (W : S → B → ℂ) (V U : Type) where
  /-- The index type `Tag` of `Expansion`. -/
  Tag : Type
  [finiteTag : Fintype Tag]
  /-- The map `aux` in the `Expansion` data, with type `Tag → Matrix S S ℂ`. -/
  aux : Tag → Matrix S S ℂ
  respect : ∀ t i j, aux t i j ≠ 0 → W i = W j
  /-- The kernel of `Expansion`, with type `Tag → Matrix V U (MvPolynomial B ℂ)`. -/
  ker : Tag → Matrix V U (MvPolynomial B ℂ)

attribute [instance] Expansion.finiteTag

/--
The `Expansion` value assembled from `Matrix.of fun i j => ∑ t, E.aux t i.1 j.1 * MvPolynomial.eval
(W i.1) (E.ker t i.2 j.2)`.
-/
def Expansion.mat (E : Expansion W V U) : Matrix (S × V) (S × U) ℂ :=
  Matrix.of fun i j =>
    ∑ t, E.aux t i.1 j.1 * MvPolynomial.eval (W i.1) (E.ker t i.2 j.2)

/-- The condition `∀ t i j, (E.ker t i j).totalDegree ≤ d` in the `Expansion` construction. -/
def Expansion.LowDeg (E : Expansion W V U) (d : ℕ) : Prop :=
  ∀ t i j, (E.ker t i j).totalDegree ≤ d

/-! ## Good behavior -/

open Classical in
/-- One sector-row plays another. -/
def Plays {R : Type} [Semiring R] [Fintype V]
    (A : Matrix (S × V) (S × U) R) (i : S) (x : V → R) (j : S) (y : U → R) : Prop :=
  ∀ k u, ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0

/-- The `Compiler` value assembled from `m.prod (fun j n => (x j)^n)`. -/
def powMon {σ R : Type} [CommMonoid R] (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun j n => (x j)^n)

/-- Evaluation row on a product of monomial bases. -/
def ev₂ {σ τ R : Type} [CommMonoid R] (a : V → σ →₀ ℕ) (b : U → τ →₀ ℕ)
    (x : σ → R) (y : τ → R) (i : V × U) : R :=
  powMon (a i.1) x * powMon (b i.2) y

/-- Exponents include all monomials up to this degree. -/
def Spans {σ : Type} (d : ℕ) (a : V → σ →₀ ℕ) : Prop :=
  ∀ m : σ →₀ ℕ, Finsupp.degree m ≤ d → ∃ i, a i = m

/-- The condition `∀ i, Finsupp.degree (a i) ≤ d` in the `Compiler` construction. -/
def BoundedDeg {σ : Type} (d : ℕ) (a : V → σ →₀ ℕ) : Prop :=
  ∀ i, Finsupp.degree (a i) ≤ d

/--
A gate in sector `i` subtracts `w` from the first memory slot and
swaps the second memory slot with the polynomial state.
-/
def Reads {H Y Y' M M' : Type} [Fintype Y'] [Fintype M']
    (A : Matrix (S × Y' × M') (S × Y × M) ℂ)
    (y' : Y' → H →₀ ℕ) (m' : M' → B ⊕ H →₀ ℕ)
    (y : Y → H →₀ ℕ) (m : M → B ⊕ H →₀ ℕ)
    (i : S) (w : B → ℂ) : Prop :=
  ∀ v x t, Plays A i (ev₂ y' m' v (Sum.elim x t)) i (ev₂ y m t (Sum.elim (x - w) v))

end Expansion

/-! ## Quantitative compiler parameters -/

/--
Fixed for the obstruction. **Not** the actual gate ports.
* `B`: base point variables read from each sector.
* `H`: other state-polynomial variables, to be exchanged.
* `k`: per-coordinate grid size for the ideal target.
* `I`: idle index for the ideal target, indexing disjoint
  interpolation blocks.
* `Λ`: controls dimension slack, read/terminal deficit and
  constants in the price obstruction; chosen before `k`.
* `L`: format log-allowance also paying for the catalyst; can be
  chosen with knowledge of all other parameters.

Natural logs. All inequalities needed for validity are listed
below.
-/
structure Setup where
  /-- The base variables read from each sector. -/
  B : Type
  /-- The other state variables exchanged by the compiler. -/
  H : Type
  /-- The idle index for the disjoint interpolation blocks. -/
  I : Type
  [finB : Fintype B]
  [finH : Fintype H]
  [finI : Fintype I]
  /-- The number of grid points per coordinate for the ideal target. -/
  k : ℕ
  /-- The slack parameter used in the dimension and price estimates. -/
  Λ : ℝ
  /-- The logarithmic format allowance, including the cost of the catalyst. -/
  L : ℝ

attribute [instance] Setup.finB Setup.finH Setup.finI

namespace Setup

variable (s : Setup)

/-- The number of base variables read from a sector. -/
def b := Fintype.card s.B
/-- The number of additional state variables. -/
def h := Fintype.card s.H

/--
The compatibility conditions on the `Setup` data given by `pos`, `idle`, `slack`, `size`, `length`.
-/
structure Valid : Prop where
  pos : 0 < s.b
  idle : Nonempty s.I
  slack : 100 + (s.b : ℝ) + (s.h : ℝ) ≤ s.Λ
  size : s.Λ ^ 100 ≤ Real.log s.k
  length : 10 * ((s.k : ℝ) ^ (s.b + 1) + Real.log (Fintype.card s.I)) ≤ s.L

/-- Safety factor. -/
def R : ℝ := s.Λ ^ 10

/-- Precision multiplier in the obstruction's arithmetic step. -/
def cost : ℝ := s.R ^ 100

/-- Absolute budget for rank corrections in the obstruction. -/
def budget : ℝ :=
  Real.exp (-(s.Λ ^ 12)) * Fintype.card s.I * (s.k : ℝ) ^ (2 * (s.b + s.h))

/-- Required sample/interpolation and input degree. -/
def degree : ℕ := 4 * (s.b + s.h) * s.k

variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']

/-- Sufficient terminal hypotheses for a path expansion. `Y`, `Y'`
are slope indices besides sector `S`; `M`, `M'` are memory indices.
No bound on entries of the main kernel or sector matrices is needed. -/
structure Terminal {D : Type} {W : S → D → ℂ} (E : Expansion W (Y' × M') (Y × M)) : Prop where
  sectors :
    (Fintype.card S : ℝ) ≤ Real.exp s.Λ * Fintype.card s.I * (s.k : ℝ) ^ s.b
  slopeIn : (Fintype.card Y : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h
  slopeOut : (Fintype.card Y' : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h
  kernel : ∃ n : ℕ, (n : ℝ) ≤ Real.exp s.Λ * s.k ∧ E.LowDeg n
  alphabet : Real.log (Fintype.card E.Tag) ^ 4 ≤ Real.log s.k
  planes : ∃ d ≤ s.b, ∃ g : ℝ,
    g * (s.k : ℝ) ^ d ≤ Real.exp (((s.b : ℝ) - s.Λ⁻¹) * Real.log s.k) ∧
    Samples.Covered d g W

/-- Good action hypotheses. Sectors used in the witness are laid out in
a product (`I` × samples) injected into the available sector type.
`q` measures extraction cost (one can inflate `q` at will if enough
precision is available). -/
structure Demonstration (A : Matrix (S × Y' × M') (S × Y × M) ℂ) (q : ℝ) where
  /-- The map `y'` in the `Demonstration` data, with type `Y' → s.H →₀ ℕ`. -/
  y' : Y' → s.H →₀ ℕ
  /-- The map `m'` in the `Demonstration` data, with type `M' → s.B ⊕ s.H →₀ ℕ`. -/
  m' : M' → s.B ⊕ s.H →₀ ℕ
  /-- The map `y` in the `Demonstration` data, with type `Y → s.H →₀ ℕ`. -/
  y : Y → s.H →₀ ℕ
  /-- The map `m` in the `Demonstration` data, with type `M → s.B ⊕ s.H →₀ ℕ`. -/
  m : M → s.B ⊕ s.H →₀ ℕ
  states : Spans s.degree y
  memory : Spans s.degree m
  /-- The index type `J` of `Demonstration`. -/
  J : Type
  [finJ : Fintype J]
  /-- The map `pick` in the `Demonstration` data, with type `s.I × J → S`. -/
  pick : s.I × J → S
  inj : Function.Injective pick
  /-- The map `sample` in the `Demonstration` data, with type `s.I → J → s.B → ℂ`. -/
  sample : s.I → J → s.B → ℂ
  solves : ∀ i, Samples.Resolves s.degree q (sample i)
  action : ∀ i j, Reads A y' m' y m (pick (i, j)) (sample i j)
  size : ∀ i j l, ‖sample i j l‖ ≤ Real.exp (q / s.k)
  sufficient : 0 ≤ q
  widths :
    ∃ d : ℕ, (s.k : ℝ) * d ≤ q ∧ BoundedDeg d y' ∧ BoundedDeg d m'
  sectors : (Fintype.card S : ℝ) ≤ Real.exp q
  stateIn : (Fintype.card Y : ℝ) ≤ Real.exp q
  stateOut : (Fintype.card Y' : ℝ) ≤ Real.exp q
  memIn : (Fintype.card M : ℝ) ≤ Real.exp q
  memOut : (Fintype.card M' : ℝ) ≤ Real.exp q

attribute [instance] Demonstration.finJ

/-- The `Setup` value assembled from `s.R ^ 101 * (s.L + q)`. -/
def threshold (q : ℝ) : ℝ := s.R ^ 101 * (s.L + q)

end Setup

end OAI.NumberTheory.Transcendence.Compiler
