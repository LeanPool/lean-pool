/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126StationarySupportNoLeakageCore
public import LeanPool.CyclicCompressionKMS.C126PsdPurification

/-!
# C126: positive-definite stationary support wrapper

The core uses the accepted inclusion and faithful-square interfaces. The
positive-definite factor is supplied by accepted C126PsdPurification. Guarded
compilation and ordinary fully rooted axiom audits have separate run receipts.
-/

@[expose] public section

open scoped ComplexOrder Kronecker
open Matrix C126RecurrentInclusionTransport
  C126StationarySupportNoLeakageCore C126PsdPurification

namespace C126StationarySupportNoLeakage

variable {C R E : Type*} [Fintype C] [Fintype R] [Fintype E]
  [DecidableEq C] [DecidableEq R] [DecidableEq E]

/-- Faithfulness supplies the factor needed by the accepted square-zero
theorem. No no-leakage or charge-invariance hypothesis is present. -/
theorem stationary_support_no_leakage
    (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (σ : Op R) (hσ : σ.PosDef)
    (W : Matrix (C × E) C ℂ)
    (hstationary : ∀ Z : Op C,
      Matrix.trace (extend J σ * (Wᴴ * lift (E := E) Z * W)) =
        Matrix.trace (extend J σ * Z)) :
    leakage J W = 0 := by
  exact stationary_support_no_leakage_of_factor J hJ σ
    (purificationFactor σ) (purificationFactor σ)⁻¹
    (purificationFactor_factorization σ hσ.posSemidef)
    (faithfulFactor_right_inverse σ hσ) W hstationary

/-- The requested explicit restricted dilation and its isometry equation.
The full-state stationarity premise is exactly for tau = J sigma J†. -/
theorem stationary_support_restriction
    (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (σ : Op R) (hσ : σ.PosDef)
    (W : Matrix (C × E) C ℂ) (hW : Wᴴ * W = 1)
    (hstationary : ∀ Z : Op C,
      Matrix.trace (extend J σ * (Wᴴ * lift (E := E) Z * W)) =
        Matrix.trace (extend J σ * Z)) :
    leakage J W = 0 ∧
      W * J = lift (E := E) J * restrictedDilation J W ∧
      (restrictedDilation J W)ᴴ * restrictedDilation J W = 1 := by
  exact stationary_support_restriction_of_factor J hJ σ
    (purificationFactor σ) (purificationFactor σ)⁻¹
    (purificationFactor_factorization σ hσ.posSemidef)
    (faithfulFactor_right_inverse σ hσ) W hW hstationary

end C126StationarySupportNoLeakage

-- Ordinary fully rooted owned-theorem audits.
