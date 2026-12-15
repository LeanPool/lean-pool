/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Density.Integral
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Gram.GramVolume
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Riemannian.Metric

/-!
# Riemannian: Metric Density
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

namespace Riemannian

variable {X E : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]

/-- Sends `x` to `Gram.density (g x)`. -/
def density (g : Riemannian X) (n : ℕ) : Density X n ℝ := fun x => Gram.density (g x)

/-- Relative density `g/h`. -/
def relativeDensity (g h : Riemannian X) : X → ℝ := fun x => Gram.relativeDensity (g x) (h x)

/-- Volume measure of a Riemannian metric. -/
def volumeMeasure [MeasurableSpace X] (g : Riemannian X) : Measure X :=
  (g.density (Module.finrank ℝ E)).volume

end Riemannian

end Yamabe.Manifolds

end

end

end ExoticFourSphere
