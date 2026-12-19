/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-! # Spectral radius of real matrices -/

@[expose] public section

namespace BBL

/-- The spectral radius of a real matrix, viewed as a complex matrix. -/
noncomputable def specRad {n : Type*} [Fintype n] (M : Matrix n n ℝ) : ℝ :=
  (spectralRadius ℂ (M.map Complex.ofReal)).toReal

end BBL
