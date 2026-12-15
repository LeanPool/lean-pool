/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174FockTranslation
public import LeanPool.FiniteRingFermionSupport.C174Density

/-!
# Translation invariance of the product target
-/

open scoped Matrix

@[expose] public section

namespace C174Fock

variable {N : ℕ} [NeZero N]

theorem translateOp_diagonal (t : ZMod N) (d : Config N → ℂ) :
    translateOp t (Matrix.diagonal d) = Matrix.diagonal d := by
  have hcomm : translation t * Matrix.diagonal d = Matrix.diagonal d * translation t :=
    (Matrix.commute_diagonal (phaseWeight (C174Fourier.shiftPhase t)) d).eq
  rw [translateOp, hcomm, mul_assoc, (translation_unitary t).1, mul_one]

theorem translateOp_density (t : ZMod N) (f : Fin N → ℝ) :
    translateOp t (C174Density.density f) = C174Density.density f :=
  translateOp_diagonal t (fun q => (C174Density.weight f q : ℂ))

theorem translateOp_halfDensity (t : ZMod N) (f : Fin N → ℝ) :
    translateOp t (C174Density.halfDensity f) = C174Density.halfDensity f :=
  translateOp_diagonal t (fun q => (Real.sqrt (C174Density.weight f q) : ℂ))

end C174Fock

end
