/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianCutoffLimit
public import LeanPool.C187.C187PhysicalSymmetry

/-! The exact signed and trap cutoffs inherit the physical permutation symmetry. -/

@[expose] public section

open Filter MeasureTheory

namespace C187.PassB

variable {N M : ℕ}

/-- The total cutoff preserves the actual almost-everywhere physical
potential symmetry under each separate species permutation. -/
theorem signedPhysicalCutoff_relabel {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z) (p : SpeciesPermutations N M)
    (ωx ωy g : ℝ) (n : ℕ) :
    let W := signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n
    (fun x => W (relabel p x)) =ᵐ[volume] W := by
  intro W
  filter_upwards [configurationPairWeight_relabel hw heven p] with x hx
  change signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n (relabel
      p x) =
    signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n x
  change configurationPairWeight w (relabel p x) = configurationPairWeight w x at hx
  rw [signedTrapPairCutoff, signedTrapPairCutoff, oscillatorWeight_relabel, hx]

end C187.PassB
