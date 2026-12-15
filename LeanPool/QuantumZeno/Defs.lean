/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
-- Modified for Lean Pool to use the pool module system and pinned dependencies.

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Definitions

The exponential giving the time evolution of a finite-dimensional quantum system.
-/

@[expose] public section

open NormedSpace

namespace Zeno

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `U(s) = e^{−isH}` for a matrix `H` and a time `s`. For a Hermitian `H` (a Hamiltonian) it is
the unitary time evolution. -/
noncomputable def evol (H : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  exp ((-(s : ℂ) * Complex.I) • H)

end Zeno
