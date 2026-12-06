/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113KMSCovariance

/-! The representation-independent reduction from thermal tail injectivity to zero noise. -/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace C113

open KMSCovariance

variable {d a interval label : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
local notation "Op" => Matrix d d ℂ

/-- If thermal conjugation followed by all forbidden coefficient tests is injective on each
local traceless subspace, then every complete narrow strict-KMS representation has zero
centered jumps. The drift, the number of jumps and the interval of each jump are arbitrary. -/
theorem centered_zero_of_thermal_tail_injective {M : Op} (hM : M.PosDef)
    (C : Op) (J : a → Op) (S : interval → Submodule ℂ Op) (test : label → Op →ₗ[ℂ] ℂ)
    (hI : ∀ i, (1 : Op) ∈ S i)
    (hstar : ∀ i (A : Op), A ∈ S i → Aᴴ ∈ S i)
    (htestI : ∀ j, test j 1 = 0)
    (htestS : ∀ i j (A : Op), A ∈ S i → test j A = 0)
    (hInjective : ∀ i (A : Op), A ∈ S i → A.trace = 0 →
      (∀ j, test j (M * A * M⁻¹) = 0) → A = 0)
    (hSupport : ∀ b, ∃ i, J b ∈ S i)
    (hKMS : ∀ X, driftGenerator C J (modularSandwich M X) =
      modularSandwich M (driftGenerator Cᴴ (fun b => (J b)ᴴ) X)) :
    ∀ b, center (J b) = 0 := by
  intro b
  obtain ⟨i, hi⟩ := hSupport b
  have hs := hstar i _ (center_mem_submodule (hI i) hi)
  have ht : (center (J b))ᴴ.trace = 0 := by
    rw [Matrix.trace_conjTranspose, trace_center, star_zero]
  have hz := hInjective i _ hs ht fun j =>
    reverse_center_forbidden_zero_of_posDef hM C J hKMS (test j) (htestI j)
      (fun c => by
        obtain ⟨ic, hc⟩ := hSupport c
        exact htestS ic j _ hc) b
  simpa using congrArg Matrix.conjTranspose hz

end C113
