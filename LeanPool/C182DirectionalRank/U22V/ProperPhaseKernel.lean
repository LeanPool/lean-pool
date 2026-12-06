/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.TriadPencil
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.FinCases

/-! Retained Fourier coefficient primitives for the measured aperture proof. -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace U22V

/-- Only the 3→1 bond carries the positive phase. This is the unshifted source Gram. -/
def phaseGram (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := triadPencil 1 z z⁻¹

/-- The determinant of the compressed tagged kernel at an ordered array of sample points. -/
def taggedCorrelation {X : Type*} (z : ℂ) (label : X → Fin 3) (K : X → X → ℂ)
    {n : ℕ} (p : Fin n → X) : ℂ :=
  (Matrix.of fun a b => phaseGram z (label (p a)) (label (p b)) * K (p a) (p b)).det

/-- DUALITY's sign and scaling: the occupied Fourier band is −R A in the position-probe
experiment. The Bochner integral is with respect to ordinary Euclidean volume. -/
def apertureBandKernel {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ)
    (p q : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((R / (2 * Real.pi)) ^ d : ℝ) : ℂ) *
    ∫ x in A, Complex.exp (((R * inner ℝ x (q - p) : ℝ) : ℂ) * Complex.I)

/-- A selected pocket label paired with a point of the ambient Euclidean space. -/
abbrev ProbePoint (d : ℕ) (S : Finset (Fin 3)) := S × EuclideanSpace ℝ (Fin d)

/-- Counting measure over the selected pockets times spatial Lebesgue volume, restricted
separately to each pocket. The type also handles the empty selected set. -/
def probeMeasure {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) : Measure (ProbePoint d S) :=
  ((Measure.count : Measure S).prod volume).restrict {p | p.2 ∈ Ω p.1.val}


end U22V
