/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Density.FrameEvaluation
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Gram.Forms

/-!
# Gram: Gram Volume
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds

namespace Gram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gram matrix defined by `.of fun i j => g (Density.col e i) (Density.col e j)`. -/
def gramMatrix {n : ℕ} (g : Gram E) (e : (Fin n → ℝ) →L[ℝ] E) :
    Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => g (Density.col e i) (Density.col e j)

/-- Metric density evaluated on frame. -/
def density {n : ℕ} (g : Gram E) (e : (Fin n → ℝ) →L[ℝ] E) : ℝ :=
  Real.sqrt (g.gramMatrix e).det

/-- Relative density of two metrics on one tangent space. -/
def relativeDensity (g h : Gram E) : ℝ :=
  let e := Density.someFrame E (Module.finrank ℝ E)
  g.density e / h.density e

end Gram

end Yamabe.Manifolds

end

end

end ExoticFourSphere
