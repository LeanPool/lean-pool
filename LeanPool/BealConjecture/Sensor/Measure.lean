/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Bose
public import LeanPool.BealConjecture.Bose.Existence
public import LeanPool.BealConjecture.Profile.Radial

/-! Integrability for the stage radial measures. -/

public section
noncomputable section


namespace OAI.NumberTheory.Beal.Sensor

open Profile MeasureTheory Cone

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p)
  (I : Sector) (b : ℝ)

theorem μ_ae_pos : ∀ᵐ r ∂(L.μ I b), 0 < r :=
  Filter.Eventually.filter_mono (ae_mono (L.bose.μ_le_logHaar I b)) logHaar_ae_pos

theorem integral_ready {f : ℝ → ℝ} (hf : Radial 0 f) :
    Integrable f (L.μ I b) := by
  simpa using hf.integrable (μ_ae_pos L I b) (fun _ => L.bose.μ_Ici_lt_top I b)

end OAI.NumberTheory.Beal.Sensor
