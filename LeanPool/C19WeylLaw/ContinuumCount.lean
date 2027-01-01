/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.FiniteLabelEquiv
public import Mathlib.Data.Set.Card

/-!
# The full continuum periodic-box count at a finite threshold

The comparison modes are all integer triples, not just labels already
selected by a finite C19 torus. Their fixed-threshold sublevel set is
finite: a sufficiently large integer cube contains all of it. The
`Set.ncard` count is therefore exactly the count inside that cube.
-/

@[expose] public section

namespace WeylC19

noncomputable section

/-- Count all integer-triple modes below a continuum comparison threshold.
Finiteness at a fixed threshold is proved separately below. -/
def continuumSpectralCount (boxLength threshold : ℝ) : ℕ :=
  Set.ncard {integerLabel : Fin 3 → ℤ |
    integerBoxStiffness boxLength integerLabel ≤ threshold}

/-- The continuum count is exactly the finite cube count once the cube
exceeds the quadratic comparison radius. No continuum modes are truncated. -/
theorem continuum_count_eq_integer_cube
    (boxLength threshold : ℝ) (cutoff : ℕ)
    (hbox : 0 < boxLength)
    (hcutoff : threshold <
      12 * (2 * Real.pi / boxLength) ^ 2 * (cutoff : ℝ) ^ 2) :
    continuumSpectralCount boxLength threshold =
      ((integerCube cutoff).filter fun integerLabel =>
        integerBoxStiffness boxLength integerLabel ≤ threshold).card := by
  unfold continuumSpectralCount
  have hset :
      {integerLabel : Fin 3 → ℤ |
        integerBoxStiffness boxLength integerLabel ≤ threshold} =
      (↑((integerCube cutoff).filter fun integerLabel =>
        integerBoxStiffness boxLength integerLabel ≤ threshold) :
          Set (Fin 3 → ℤ)) := by
    ext integerLabel
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    constructor
    · intro hlow
      exact ⟨continuum_low_labels_in_integer_cube boxLength threshold cutoff
        hbox hcutoff integerLabel hlow, hlow⟩
    · exact And.right
  rw [hset, Set.ncard_coe_finset]

end
end WeylC19
