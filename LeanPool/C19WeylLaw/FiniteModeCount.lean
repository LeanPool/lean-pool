/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.NativeSpectrum
public import LeanPool.LatticeDiracDerivation.FinitePeriodicFourierBasis

/-!
# Count the actual finite periodic C19 Fourier modes

The finite Fourier family and its completeness are imported from
LeanDiracDerivation at commit `2f6c5c4`. This file defines the spectral
threshold predicate on those distinct labels and applies the finite action
Hessian theorem. The mixed Core/Dirac pins passed hosted Lean together.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section


/-- Compiled action-Hessian application for a quantized periodic character at
the V3.7 vacuum radius. This reuses the earlier Dirac certificate; it does
not introduce an assumed dispersion operator. -/
theorem quantizedActionHessianCertificate (L : ℕ) [NeZero L]
    (label : PeriodicCubicMomentum L) (position : UniformCell2)
    (component : Fin 2) (site : PeriodicCubicSite L)
    (testAmplitude : ℂ) :
    AnalyticHasDerivAt
      (fun eps : ℝ =>
        potentialFirstVariation 19
          (uniformTransverseState 19 eps
            (periodicModeField (periodicC19QuantizedMode L label) (position 0))
            (periodicModeField (periodicC19QuantizedMode L label) (position 1)))
          (periodicTransverseComponentDirection component
            (periodicSingleSiteScalarDirection site testAmplitude))
          (c19Bond (periodicC19Geometry L)))
      (-uniformScalarRealPair
        (periodicModeField (periodicC19QuantizedMode L label)
          ((uniformVacuumModalAcceleration 19
            (periodicQuantizedMomentum L label) position) component) site)
        testAmplitude) 0 :=
  periodic_c19_action_hessian_mode_force
    (L := L) (momentum := periodicQuantizedMomentum L label)
    19 (by norm_num) (periodicC19QuantizedMode L label)
    position component site testAmplitude

/-- The selected mode labels cover the complete finite periodic Fourier basis
exactly once. This is an application of Dirac's earlier basis theorem. -/
theorem finite_labels_bijective (L : ℕ) [NeZero L] :
    Function.Bijective (periodicQuantizedAddChar L) :=
  periodic_quantized_add_char_bijective L

/-- Each periodic lattice direction supplies exactly `L` possible labels. -/
theorem finite_label_count (L : ℕ) [NeZero L] :
    Fintype.card (PeriodicCubicMomentum L) = L ^ 3 := by
  simp [PeriodicCubicMomentum]

/-- Number of distinct periodic scalar C19 modes with native spatial
stiffness excess below the given threshold. Eigenvalue degeneracy is counted
by its independent Fourier characters, as Weyl's law requires. -/
def finiteSpectralCount (L : ℕ) [NeZero L] (threshold : ℝ) : ℕ :=
  (Finset.univ.filter fun label : PeriodicCubicMomentum L =>
    c19TransportSymbol (periodicQuantizedMomentum L label) ≤ threshold).card

/-- The same count expressed using the squared rate of the finite action
Hessian at the native vacuum, after subtracting its rest gap. -/
def finiteActionGapCount (L : ℕ) [NeZero L] (threshold : ℝ) : ℕ :=
  (Finset.univ.filter fun label : PeriodicCubicMomentum L =>
    uniformVacuumModalSquare 19 (periodicQuantizedMomentum L label) - 19 ^ 2 ≤
      threshold).card

/-- The spectral predicate is exactly the action-derived gap predicate on
each finite Fourier label, with no separate continuum operator inserted. -/
theorem finite_spectral_count_is_action_gap (L : ℕ) [NeZero L]
    (threshold : ℝ) :
    finiteSpectralCount L threshold = finiteActionGapCount L threshold := by
  unfold finiteSpectralCount finiteActionGapCount uniformVacuumModalSquare
  congr 1
  ext label
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h <;> nlinarith

theorem finite_spectral_count_le_total (L : ℕ) [NeZero L]
    (threshold : ℝ) : finiteSpectralCount L threshold ≤ L ^ 3 := by
  calc
    finiteSpectralCount L threshold ≤
        Fintype.card (PeriodicCubicMomentum L) := by
      unfold finiteSpectralCount
      simpa using Finset.card_le_card
        (Finset.filter_subset (s := (Finset.univ : Finset (PeriodicCubicMomentum L)))
          (p := fun label =>
            c19TransportSymbol (periodicQuantizedMomentum L label) ≤ threshold))
    _ = L ^ 3 := finite_label_count L

end
end WeylC19
