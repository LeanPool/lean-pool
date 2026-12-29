/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Proofs.HoffmanBasis

/-! # The Hoffman basis and its free generators -/

public section

local notation "Qalg" => algebraicClosure ℚ ℂ

namespace OAI.NumberTheory.Transcendence.MixedTate

theorem Hoffman.algebraicIndependent_pi_oddZeta :
    AlgebraicIndependent Qalg (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3)) :=
  Hoffman.PiOddIndependent.assembled

theorem Hoffman.hoffman_basis : Hoffman.HoffmanBasisOver ℚ ∧ Hoffman.HoffmanBasisOver Qalg :=
  Hoffman.HoffmanBasis.assembled

theorem Hoffman.hoffman_basis_rat : Hoffman.HoffmanBasisOver ℚ :=
  Hoffman.hoffman_basis.1

theorem Hoffman.hoffman_basis_alg : Hoffman.HoffmanBasisOver Qalg :=
  Hoffman.hoffman_basis.2

theorem Hoffman.free_generators :
    Hoffman.FreeGeneratorsOver ℚ ∧ Hoffman.FreeGeneratorsOver Qalg :=
  OAI.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assembled

theorem Hoffman.free_generators_rat : Hoffman.FreeGeneratorsOver ℚ :=
  Hoffman.free_generators.1

theorem Hoffman.free_generators_alg : Hoffman.FreeGeneratorsOver Qalg :=
  Hoffman.free_generators.2

end OAI.NumberTheory.Transcendence.MixedTate
