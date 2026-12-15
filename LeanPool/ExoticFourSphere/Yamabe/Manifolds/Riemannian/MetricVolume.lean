/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Gram.OrientationGram
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Form.ExteriorDerivative
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Riemannian.MetricDensity

/-!
# Riemannian: Metric Volume
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

open Yamabe.Fredholm

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Riemannian

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X E]

/-- Oriented metric volume n-form. -/
def volumeForm (g : Riemannian X) (o : Orientation X) (n : ℕ) : Form X ℝ n :=
  fun x => Gram.volForm (g x) (o x) n

/-- Ratio by the oriented metric volume form. -/
def ratio (g : Riemannian X) (o : Orientation X) {n : ℕ} (ω : Form X V n) : X → V :=
  fun x => Gram.ratio (g x) (o x) (ω x)

end Riemannian

end Yamabe.Manifolds

end

end

end ExoticFourSphere
