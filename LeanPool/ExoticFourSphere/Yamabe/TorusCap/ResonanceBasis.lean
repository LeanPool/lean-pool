/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.TorusMatter

/-! Spinor basis vectors are weight vectors. -/

namespace ExoticFourSphere

namespace Yamabe.TorusCap.ResonanceSupport
open Yamabe.Monopole

public theorem basis_gauge (d : DiagonalTorus) (b : Weight) :
    Spinor.gauge (DiagonalTorus.gauge d) (Spinor.basis b) = (b.char d : ℂ) • Spinor.basis b := by
  apply Spinor.ext
  intro j
  rw [Spinor.gauge_gauge, Spinor.smul_apply, Spinor.basis_apply]
  split
  · next h => rw [h]
  · simp only [mul_zero]

end Yamabe.TorusCap.ResonanceSupport

end ExoticFourSphere
