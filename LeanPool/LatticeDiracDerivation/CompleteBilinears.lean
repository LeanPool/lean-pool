/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.GeneratedLorentzTransformations
public import LeanPool.LatticeDiracDerivation.NonforwardGordon

/-!
# complete covariant bilinear family

All operators are compositions of the cubical gamma operators already present
in the covariant-spinor result.  In particular, gamma-five is derived here rather than supplied as a
new matrix.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- Gamma-five constructed from the inherited four covariant gamma operators. -/
def covariantObservableGammaFive (z : CubicalCell4) : CubicalCell4 :=
  fun component => Complex.I *
    covariantSpinorGamma 0
      (covariantSpinorGamma 1
        (covariantSpinorGamma 2 (covariantSpinorGamma 3 z))) component

/-- The scalar member of the complete covariant bilinear family. -/
def covariantObservableScalarBilinear (left right : CubicalCell4) : ℂ :=
  covariantSpinorDiracBilinear left (fun z => z) right

/-- Pseudoscalar bilinear formed with gamma-five. -/
def covariantObservablePseudoscalarBilinear (left right : CubicalCell4) : ℂ :=
  covariantSpinorDiracBilinear left covariantObservableGammaFive right

/-- Vector bilinear for covariant index `mu`. -/
def covariantObservableVectorBilinear
    (mu : Fin 4) (left right : CubicalCell4) : ℂ :=
  covariantSpinorDiracBilinear left (covariantSpinorGamma mu) right

/-- Axial-vector bilinear for covariant index `mu`. -/
def covariantObservableAxialBilinear
    (mu : Fin 4) (left right : CubicalCell4) : ℂ :=
  covariantSpinorDiracBilinear left
    (fun z => covariantSpinorGamma mu (covariantObservableGammaFive z)) right

/-- Antisymmetric tensor bilinear for covariant indices `mu` and `nu`. -/
def covariantObservableTensorBilinear
    (mu nu : Fin 4) (left right : CubicalCell4) : ℂ :=
  covariantSpinorDiracBilinear left (covariantSpinorSigma mu nu) right

theorem covariant_observable_gamma_five_square (z : CubicalCell4) :
    covariantObservableGammaFive (covariantObservableGammaFive z) = z := by
  funext component
  fin_cases component <;>
    simp [covariantObservableGammaFive, covariantSpinorGamma, cubicalGammaTime,
      cubicalGammaSpace, cubicalAlpha, cubicalStandardBeta,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem covariant_observable_gamma_five_anticommutes
    (mu : Fin 4) (z : CubicalCell4) :
    (fun component =>
      covariantObservableGammaFive (covariantSpinorGamma mu z) component +
        covariantSpinorGamma mu (covariantObservableGammaFive z) component) = 0 := by
  funext component
  fin_cases mu <;> fin_cases component <;>
    simp [covariantObservableGammaFive, covariantSpinorGamma, cubicalGammaTime,
      cubicalGammaSpace, cubicalAlpha, cubicalStandardBeta,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ]

theorem covariant_observable_tensor_bilinear_antisymmetric
    (mu nu : Fin 4) (left right : CubicalCell4) :
    covariantObservableTensorBilinear nu mu left right =
      -covariantObservableTensorBilinear mu nu left right := by
  simp [covariantObservableTensorBilinear, covariantSpinorDiracBilinear, covariantSpinorSigma,
    Fin.sum_univ_four]
  ring

/-- Certificate for gamma-five identities and the five standard bilinear
classes. -/
structure CompleteBilinearCertificate : Prop where
  gammaFiveSquare : ∀ z, covariantObservableGammaFive (covariantObservableGammaFive z) = z
  gammaFiveAnticommutes : ∀ mu z,
    (fun component =>
      covariantObservableGammaFive (covariantSpinorGamma mu z) component +
        covariantSpinorGamma mu (covariantObservableGammaFive z) component) = 0
  tensorAntisymmetric : ∀ mu nu left right,
    covariantObservableTensorBilinear nu mu left right =
      -covariantObservableTensorBilinear mu nu left right

theorem complete_bilinears : CompleteBilinearCertificate where
  gammaFiveSquare := covariant_observable_gamma_five_square
  gammaFiveAnticommutes := covariant_observable_gamma_five_anticommutes
  tensorAntisymmetric := covariant_observable_tensor_bilinear_antisymmetric

end
end LeanDirac
