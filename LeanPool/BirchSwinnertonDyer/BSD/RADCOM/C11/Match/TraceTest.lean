/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Defs

/-! # Trace tests -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

/-- Two halves. -/
abbrev Twin (r : ℕ) := (Fin r → ℝ) × (Fin r → ℝ)

/-- Covariance sum over axes. -/
def traceTest {r : ℕ} {ι : Type} (T : Twin r →ₗ[ℝ] QCol ι) : HMat ι :=
  (∑ i : Fin r, (T (Pi.single i 1, 0)).cov) + ∑ i : Fin r, (T (0, Pi.single i 1)).cov

end OAI.NumberTheory.BSD.RADCOM.C11
