/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.FixedIntegerLabels

/-!
# Counting the actual finite Fourier modes by signed integer triples

The finite spectral count uses the complete, distinct Fourier labels from
the Dirac provider. Mathlib's signed representatives map those labels
injectively into integer triples. This module changes the count's coordinates
without creating modes or discarding degeneracies.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section

/-- Signed integer triple corresponding to one actual periodic Fourier mode. -/
def signedIntegerLabel (L : ℕ)
    (label : PeriodicCubicMomentum L) : Fin 3 → ℤ :=
  fun axis => (label axis).valMinAbs


/-- Distinct finite Fourier modes have distinct signed integer triples. -/
theorem signed_integer_label_injective (L : ℕ) :
    Function.Injective (signedIntegerLabel L) := by
  intro left right heq
  funext axis
  exact ZMod.injective_valMinAbs (congrFun heq axis)

/-- The signed integer triples of all native modes below one threshold. -/
def signedLowLabels (L : ℕ) [NeZero L] (threshold : ℝ) :
    Finset (Fin 3 → ℤ) :=
  (Finset.univ.filter fun label : PeriodicCubicMomentum L =>
    c19TransportSymbol (periodicQuantizedMomentum L label) ≤ threshold).image
      (signedIntegerLabel L)

/-- Re-express the exact native low-energy mode count as an integer-triple
count without changing multiplicity. -/
theorem finite_signed_count_eq (L : ℕ) [NeZero L] (threshold : ℝ) :
    finiteSpectralCount L threshold = (signedLowLabels L threshold).card := by
  unfold finiteSpectralCount signedLowLabels
  exact (Finset.card_image_of_injective _ (signed_integer_label_injective L)).symm

/-- Every integer triple in the native low-energy count obeys the same
refinement-independent coordinate bound proved from the full C19 symbol. -/
theorem signed_low_label_integer_bound (L : ℕ) [NeZero L]
    (boxLength threshold : ℝ) (integerLabel : Fin 3 → ℤ)
    (hmem : integerLabel ∈
      signedLowLabels L ((boxLength / L) ^ 2 * threshold))
    (axis : Fin 3) :
    32 * ((integerLabel axis : ℤ) : ℝ) ^ 2 ≤
      boxLength ^ 2 * threshold := by
  change integerLabel ∈
    (Finset.univ.filter fun label : PeriodicCubicMomentum L =>
      c19TransportSymbol (periodicQuantizedMomentum L label) ≤
        (boxLength / L) ^ 2 * threshold).image (signedIntegerLabel L) at hmem
  obtain ⟨label, hlow, rfl⟩ := Finset.mem_image.mp hmem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlow
  exact finite_fixed_box_integer_bound L label axis boxLength threshold hlow

end
end WeylC19
