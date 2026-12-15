/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Parabolic.SingularKernel
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Parabolic.Generator
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Parabolic.Polynomial
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Regularising kernel decompositions

Partial derivatives of kernels on `ℝ⁴ × ℝ⁴`, used in the estimates for regularising
kernel decompositions.

Source: [Hai14, Assumption 5.1, (5.3)–(5.5)].
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace RegularityStructures

/-- The partial derivative `D^k K_n(x, y)` in the first (`D₁^k`) and second (`D₂^l`) argument
of a function on `ℝ⁴ × ℝ⁴`: the iterated derivative along the directions of `k` in the first
factor followed by those of `l` in the second. -/
def kernelDeriv (k l : Fin 4 →₀ ℕ) (F : ParabolicSpace → ParabolicSpace → ℝ)
    (x y : ParabolicSpace) : ℝ :=
  let L : List (ParabolicSpace × ParabolicSpace) :=
    (multiDirs k).map (fun v => (v, 0)) ++ (multiDirs l).map (fun v => (0, v))
  iteratedFDeriv ℝ L.length (Function.uncurry F) (x, y) (fun i => L.get i)

end RegularityStructures

end
