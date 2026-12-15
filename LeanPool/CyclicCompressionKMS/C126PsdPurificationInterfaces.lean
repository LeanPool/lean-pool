/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126PsdPurification
public import LeanPool.CyclicCompressionKMS.C126MixedSourceMoments
public import LeanPool.CyclicCompressionKMS.C126FaithfulSector

/-!
Exact interfaces to the pinned mixed-source and faithful-sector modules.
The PSD factor discharges the source-factor existence premise.
This file adds no moment derivation or sector/separation hypothesis.
-/

@[expose] public section

open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open Matrix

namespace C126PsdPurificationInterfaces

open C126PsdPurification C126MixedSourceMoments

variable {C A B E : Type*}
variable [Fintype C] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq C] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- The existing module's `purifiedDensity` is exactly the actual input eta. -/
theorem mixed_purifiedDensity_eq (η : Matrix A A ℂ) (hη : η.PosSemidef) :
    purifiedDensity (purificationFactor η) = η :=
  purificationFactor_factorization η hη

omit [DecidableEq B] in
/-- Arbitrary normalized PSD input now gives the actual physical W isometry
with R=A, using the existing theorem without reproducing its derivation. -/
theorem actual_psd_stinespring_isometry
    (η : Matrix A A ℂ) (hη : η.PosSemidef) (htrace : Matrix.trace η = 1)
    (V : Matrix (C × B) (C × A) ℂ) (hiso : Vᴴ * V = 1) :
    (associatedStinespring (purificationFactor η) V)ᴴ *
      associatedStinespring (purificationFactor η) V = 1 := by
  apply associatedStinespring_isometry (purificationFactor η) V hiso
  change Matrix.trace (purificationFactor η * (purificationFactor η)ᴴ) = 1
  exact purificationFactor_trace_one η hη htrace

/-- Exact input-eta all-moment interface, reference R=A, environmental charge
QB tensor I_A, and full catalyst powers. -/
theorem actual_psd_conserved_moments
    (QC : Matrix C C ℂ) (QA : Matrix A A ℂ) (QB : Matrix B B ℂ)
    (η : Matrix A A ℂ) (hη : η.PosSemidef)
    (V : Matrix (C × B) (C × A) ℂ)
    (hcharge : totalCharge QC QB * V = V * totalCharge QC QA)
    (hiso : Vᴴ * V = 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) •
      ((associatedStinespring (purificationFactor η) V)ᴴ *
        ((QC ^ k) ⊗ₖ ((QB ⊗ₖ (1 : Matrix A A ℂ)) ^ (n - k))) *
          associatedStinespring (purificationFactor η) V)) =
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) •
      (Matrix.trace (η * QA ^ (n - k)) • QC ^ k) := by
  have h := conserved_moments_for_induction QC QA QB (purificationFactor η) V
    hcharge hiso n
  simpa only [mixed_purifiedDensity_eq η hη] using h

omit [DecidableEq C] [DecidableEq E] in
/-- The faithful weighted-trace theorem's factor premise is now discharged
from positive definiteness. Trace-one is unnecessary for this implication. -/
theorem faithful_weighted_square_zero
    (σ : Matrix C C ℂ) (hσ : σ.PosDef) (D : Matrix E C ℂ)
    (hz : Matrix.trace (σ * (Dᴴ * D)) = 0) : D = 0 := by
  classical
  apply C126FaithfulSector.weighted_square_zero
    (purificationFactor σ) (purificationFactor σ)⁻¹
    (faithfulFactor_right_inverse σ hσ) D
  simpa only [purificationFactor_factorization σ hσ.posSemidef] using hz

/-- Direct connected faithful fixed-observable join. Stationarity remains the
actual channel condition; positive definiteness supplies its square factors. -/
theorem faithful_fixed_observable_intertwining
    (σ : Matrix C C ℂ) (hσ : σ.PosDef)
    (W : Matrix (C × E) C ℂ) (hW : C126FaithfulSector.Isometry W)
    (hstationary : ∀ Z : Matrix C C ℂ,
      Matrix.trace (σ * C126FaithfulSector.dual W Z) = Matrix.trace (σ * Z))
    (X : Matrix C C ℂ) (hfixed : C126FaithfulSector.dual W X = X) :
    C126FaithfulSector.lift X * W = W * X := by
  apply C126FaithfulSector.fixed_observable_intertwining W hW
    (purificationFactor σ) (purificationFactor σ)⁻¹
    (faithfulFactor_right_inverse σ hσ)
  · intro Z
    simpa only [purificationFactor_factorization σ hσ.posSemidef] using hstationary Z
  · exact hfixed

end C126PsdPurificationInterfaces
