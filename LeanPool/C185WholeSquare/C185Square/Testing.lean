/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Square.Marks
public import LeanPool.C185WholeSquare.C185Square.Histogram
public import LeanPool.C185WholeSquare.C185Physical.Observable
public import LeanPool.C185WholeSquare.C185Poisson.Testing

/-!
# Testing in square
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology NNReal
namespace C185Square

/-- Atom mass of a complete observed ternary field on the square. -/
def fullMass (N : ℕ) (μ : Measure ℝ) (s : ℝ) (w : Edge N → Fin 3) :=
  (grid N μ).real (squareField N s ⁻¹' {w})

end C185Square
