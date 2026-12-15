/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Fredholm.ManifoldOrientation
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Alternating.Forms
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Gram.GramVolume

/-!
# Gram: Orientation Gram
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

open Yamabe.Fredholm

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The top form `a` is positive. -/
def _root_.ExoticFourSphere.Yamabe.Fredholm.LinearOrientation.PositiveForm (o
  : LinearOrientation E) {n : ℕ}
    (a : Alternating E ℝ n) : Prop :=
  ∀ e : (Fin n → ℝ) →L[ℝ] E, Function.Bijective e → 0 < o.sgn e * a (Density.col e)

namespace Gram

/-- The oriented volume n-form (intended for E of dimension n). -/
@[irreducible] def volForm (g : Gram E) (o : LinearOrientation E) (n : ℕ) : Alternating E ℝ n :=
  Classical.epsilon fun μ =>
    ∀ e : (Fin n → ℝ) →L[ℝ] E, μ (Density.col e) = o.sgn e * Gram.density g e

/-- Ratio by the oriented volume form. -/
@[irreducible] def ratio (g : Gram E) (o : LinearOrientation E) {n : ℕ} (α : Alternating E V n)
  : V :=
  Classical.epsilon fun v => ∀ w, α w = volForm g o n w • v

end Gram

end Yamabe.Manifolds

end

end

end ExoticFourSphere
