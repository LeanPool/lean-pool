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

public import LeanPool.LatticeDiracDerivation.CompleteBilinears

/-!
# sixteen-channel Clifford closure

The five covariant classes contain 1 + 1 + 4 + 4 + 6 channels. The six tensor
labels below are the unordered index pairs; the previously proved
antisymmetry supplies every reversed pair and makes the diagonal vanish.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- The sixteen scalar, pseudoscalar, vector, axial, and independent tensor
channels. -/
inductive CovariantObservableBilinearChannel where
  | scalar
  | pseudoscalar
  | vector (mu : Fin 4)
  | axial (mu : Fin 4)
  | tensor (pair : Fin 6)
  deriving DecidableEq, Fintype

/-- Maps each of the six tensor-channel labels to its independent antisymmetric index pair. -/
def covariantObservableTensorPair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | _ => (2, 3)

/--
Returns the Clifford operator associated with a scalar, pseudoscalar, vector, axial,
or tensor channel.
-/
def covariantObservableBilinearOperator :
    CovariantObservableBilinearChannel → CubicalCell4 → CubicalCell4
  | .scalar => fun z => z
  | .pseudoscalar => covariantObservableGammaFive
  | .vector mu => covariantSpinorGamma mu
  | .axial mu => fun z => covariantSpinorGamma mu (covariantObservableGammaFive z)
  | .tensor pair =>
      covariantSpinorSigma (covariantObservableTensorPair pair).1
        (covariantObservableTensorPair pair).2

/-- Gamma operator with its spatial index lowered in the chosen signature. -/
def covariantObservableGammaLower (mu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  if mu = 0 then covariantSpinorGamma mu z
  else fun component => -covariantSpinorGamma mu z component

/-- Axial operator with an upper covariant index. -/
def covariantObservableAxialUpper (mu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  covariantSpinorGamma mu (covariantObservableGammaFive z)

/-- Axial operator with its covariant index lowered. -/
def covariantObservableAxialLower (mu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  covariantObservableGammaLower mu (covariantObservableGammaFive z)

/-- Antisymmetric sigma operator with both indices lowered. -/
def covariantObservableSigmaLower (mu nu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  if (mu = 0) = (nu = 0) then covariantSpinorSigma mu nu z
  else fun component => -covariantSpinorSigma mu nu z component

/-- Inverse of the number of complex channels in the derived spinor. -/
def covariantObservableSpinorChannelNormalization : ℂ :=
  ((Fintype.card (Fin 4) : ℕ) : ℂ)⁻¹

/-- Inverse of the two orderings of each off-diagonal antisymmetric pair. -/
def covariantObservableTensorPairNormalization : ℂ :=
  ((Fintype.card (Fin 2) : ℕ) : ℂ)⁻¹

theorem covariant_observable_spinor_channel_normalization_eq_quarter :
    covariantObservableSpinorChannelNormalization = (1 / 4 : ℂ) := by
  norm_num [covariantObservableSpinorChannelNormalization]

theorem covariant_observable_tensor_pair_normalization_eq_half :
    covariantObservableTensorPairNormalization = (1 / 2 : ℂ) := by
  norm_num [covariantObservableTensorPairNormalization]

theorem covariant_observable_bilinear_channel_count :
    Fintype.card CovariantObservableBilinearChannel = 16 := by
  decide

theorem covariant_observable_sigma_diagonal_zero (mu : Fin 4) (z : CubicalCell4) :
    covariantSpinorSigma mu mu z = 0 := by
  funext component
  simp [covariantSpinorSigma]

theorem covariant_observable_sigma_antisymmetric (mu nu : Fin 4) (z : CubicalCell4) :
    covariantSpinorSigma nu mu z = fun component => -covariantSpinorSigma mu nu z component := by
  funext component
  simp [covariantSpinorSigma]
  ring

/-- One component of the Fierz completeness identity. -/
def covariantObservableFierzEntry (a b c d : Fin 4) : Prop :=
    standardCell4Basis d a * standardCell4Basis b c =
      covariantObservableSpinorChannelNormalization *
        (standardCell4Basis b a * standardCell4Basis d c +
          covariantSpinorOperatorEntry covariantObservableGammaFive a b *
            covariantSpinorOperatorEntry covariantObservableGammaFive c d +
          (∑ mu : Fin 4,
            covariantSpinorOperatorEntry (covariantSpinorGamma mu) a b *
              covariantSpinorOperatorEntry (covariantObservableGammaLower mu) c d) -
          (∑ mu : Fin 4,
            covariantSpinorOperatorEntry (covariantObservableAxialUpper mu) a b *
              covariantSpinorOperatorEntry (covariantObservableAxialLower mu) c d) +
          covariantObservableTensorPairNormalization * ∑ mu : Fin 4, ∑ nu : Fin 4,
            covariantSpinorOperatorEntry (covariantSpinorSigma mu nu) a b *
              covariantSpinorOperatorEntry (covariantObservableSigmaLower mu nu) c d)

private def gammaColumn (mu : Fin 4) : Fin 4 → Fin 4 :=
  match mu with
  | 0 => ![0, 1, 2, 3]
  | 1 => ![3, 2, 1, 0]
  | 2 => ![3, 2, 1, 0]
  | _ => ![2, 3, 0, 1]

private def gammaCoefficient (mu : Fin 4) : Fin 4 → ℂ :=
  match mu with
  | 0 => ![1, 1, -1, -1]
  | 1 => ![1, 1, -1, -1]
  | 2 => ![-Complex.I, Complex.I, Complex.I, -Complex.I]
  | _ => ![1, -1, -1, 1]

private def gammaFiveColumn : Fin 4 → Fin 4 := ![2, 3, 0, 1]

private def gammaSignature (mu : Fin 4) : ℂ := if mu = 0 then 1 else -1

-- Evaluate the inherited monomial operators once, with arbitrary spinor
-- entries. The entry lemmas below reuse these identities for every basis state.
private theorem gamma_apply (mu row : Fin 4) (z : CubicalCell4) :
    covariantSpinorGamma mu z row = gammaCoefficient mu row * z (gammaColumn mu row) := by
  fin_cases mu <;> fin_cases row <;>
    simp [covariantSpinorGamma, cubicalGammaTime, cubicalGammaSpace, cubicalAlpha,
      cubicalStandardBeta, cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, gammaColumn, gammaCoefficient]

private theorem gamma_five_apply (row : Fin 4) (z : CubicalCell4) :
    covariantObservableGammaFive z row = z (gammaFiveColumn row) := by
  fin_cases row <;>
    simp [covariantObservableGammaFive, gamma_apply, gammaColumn, gammaCoefficient,
      gammaFiveColumn, ← mul_assoc]

private theorem gamma_entry (mu a b : Fin 4) :
    covariantSpinorOperatorEntry (covariantSpinorGamma mu) a b =
      gammaCoefficient mu a * standardCell4Basis b (gammaColumn mu a) :=
  gamma_apply mu a (standardCell4Basis b)

private theorem gamma_five_entry (a b : Fin 4) :
    covariantSpinorOperatorEntry covariantObservableGammaFive a b =
      standardCell4Basis b (gammaFiveColumn a) :=
  gamma_five_apply a (standardCell4Basis b)

private theorem gamma_lower_entry (mu a b : Fin 4) :
    covariantSpinorOperatorEntry (covariantObservableGammaLower mu) a b =
      gammaSignature mu * covariantSpinorOperatorEntry (covariantSpinorGamma mu) a b := by
  by_cases timeIndex : mu = 0 <;>
    simp [covariantSpinorOperatorEntry, covariantObservableGammaLower, gammaSignature, timeIndex]

private theorem axial_upper_entry (mu a b : Fin 4) :
    covariantSpinorOperatorEntry (covariantObservableAxialUpper mu) a b =
      gammaCoefficient mu a * standardCell4Basis b (gammaFiveColumn (gammaColumn mu a)) := by
  simp only [covariantSpinorOperatorEntry, covariantObservableAxialUpper,
    gamma_apply, gamma_five_apply]

private theorem axial_lower_entry (mu a b : Fin 4) :
    covariantSpinorOperatorEntry (covariantObservableAxialLower mu) a b =
      gammaSignature mu * covariantSpinorOperatorEntry (covariantObservableAxialUpper mu) a b := by
  by_cases timeIndex : mu = 0 <;>
    simp [covariantSpinorOperatorEntry, covariantObservableAxialLower,
      covariantObservableAxialUpper, covariantObservableGammaLower, gammaSignature, timeIndex]

private theorem sigma_entry (mu nu a b : Fin 4) :
    covariantSpinorOperatorEntry (covariantSpinorSigma mu nu) a b =
      (Complex.I / 2) *
        (gammaCoefficient mu a * gammaCoefficient nu (gammaColumn mu a) *
            standardCell4Basis b (gammaColumn nu (gammaColumn mu a)) -
          gammaCoefficient nu a * gammaCoefficient mu (gammaColumn nu a) *
            standardCell4Basis b (gammaColumn mu (gammaColumn nu a))) := by
  simp only [covariantSpinorOperatorEntry, covariantSpinorSigma, gamma_apply, mul_assoc]

private theorem sigma_lower_entry (mu nu a b : Fin 4) :
    covariantSpinorOperatorEntry (covariantObservableSigmaLower mu nu) a b =
      gammaSignature mu * gammaSignature nu *
        covariantSpinorOperatorEntry (covariantSpinorSigma mu nu) a b := by
  by_cases muTime : mu = 0 <;> by_cases nuTime : nu = 0 <;>
    simp [covariantSpinorOperatorEntry, covariantObservableSigmaLower,
      gammaSignature, muTime, nuTime]

-- The diagonal tensor entries vanish, and reversing both factors preserves
-- their product. The pair normalization then leaves one term per pair.
private theorem tensor_sum_of_pairs (f : Fin 4 → Fin 4 → ℂ)
    (diagonal : ∀ mu, f mu mu = 0) (symmetric : ∀ mu nu, f nu mu = f mu nu) :
    covariantObservableTensorPairNormalization * (∑ mu, ∑ nu, f mu nu) =
      f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  simp only [covariant_observable_tensor_pair_normalization_eq_half, Fin.sum_univ_four, diagonal]
  rw [symmetric 0 1, symmetric 0 2, symmetric 0 3,
    symmetric 1 2, symmetric 1 3, symmetric 2 3]
  ring

-- Each Clifford operator is monomial on the coordinate basis. With the
-- two output rows fixed, its scalar coefficient and input column are
-- determined. Grouping the resulting products proves all input columns
-- at once.
private theorem fierz_of_rows (a b c d : Fin 4) : covariantObservableFierzEntry a b c d := by
  have diagonal (mu : Fin 4) :
      covariantSpinorOperatorEntry (covariantSpinorSigma mu mu) a b *
        covariantSpinorOperatorEntry (covariantObservableSigmaLower mu mu) c d = 0 := by
    simp [covariantSpinorOperatorEntry, covariant_observable_sigma_diagonal_zero]
  have antisymmetric (mu nu row column : Fin 4) :
      covariantSpinorOperatorEntry (covariantSpinorSigma nu mu) row column =
        -covariantSpinorOperatorEntry (covariantSpinorSigma mu nu) row column :=
    congrFun (covariant_observable_sigma_antisymmetric mu nu (standardCell4Basis column)) row
  have symmetric (mu nu : Fin 4) :
      covariantSpinorOperatorEntry (covariantSpinorSigma nu mu) a b *
          covariantSpinorOperatorEntry (covariantObservableSigmaLower nu mu) c d =
        covariantSpinorOperatorEntry (covariantSpinorSigma mu nu) a b *
          covariantSpinorOperatorEntry (covariantObservableSigmaLower mu nu) c d := by
    rw [sigma_lower_entry nu mu, sigma_lower_entry mu nu,
      antisymmetric mu nu a b, antisymmetric mu nu c d]
    ring
  unfold covariantObservableFierzEntry
  rw [tensor_sum_of_pairs _ diagonal symmetric]
  fin_cases a <;> fin_cases c <;>
    simp only [covariant_observable_spinor_channel_normalization_eq_quarter, Fin.sum_univ_four,
      gamma_lower_entry, axial_lower_entry, sigma_lower_entry, gamma_entry, gamma_five_entry,
      axial_upper_entry, sigma_entry] <;>
    norm_num [gammaColumn, gammaCoefficient, gammaFiveColumn, gammaSignature] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

/-- The Fierz completeness relation for the sixteen matrices generated by the
cubical Clifford root.  The tensor sum runs over all ordered pairs and
therefore carries the conventional factor `1/2`. -/
theorem covariant_observable_fierz_completeness
    (a b c d : Fin 4) :
    standardCell4Basis d a * standardCell4Basis b c =
      covariantObservableSpinorChannelNormalization *
        (standardCell4Basis b a * standardCell4Basis d c +
          covariantSpinorOperatorEntry covariantObservableGammaFive a b *
            covariantSpinorOperatorEntry covariantObservableGammaFive c d +
          (∑ mu : Fin 4,
            covariantSpinorOperatorEntry (covariantSpinorGamma mu) a b *
              covariantSpinorOperatorEntry (covariantObservableGammaLower mu) c d) -
          (∑ mu : Fin 4,
            covariantSpinorOperatorEntry (covariantObservableAxialUpper mu) a b *
              covariantSpinorOperatorEntry (covariantObservableAxialLower mu) c d) +
          covariantObservableTensorPairNormalization * ∑ mu : Fin 4, ∑ nu : Fin 4,
            covariantSpinorOperatorEntry (covariantSpinorSigma mu nu) a b *
              covariantSpinorOperatorEntry (covariantObservableSigmaLower mu nu) c d) :=
  fierz_of_rows a b c d

/-- Close a Fierz matrix-entry goal using the public completeness theorem. -/
macro "covariantObservableFierzFinish" : tactic =>
  `(tactic| exact covariant_observable_fierz_completeness _ _ _ _)

/-- Certificate for channel counting, derived normalizations, sigma
antisymmetry, and Fierz completeness. -/
structure BilinearCliffordClosureCertificate : Prop where
  channelCount : Fintype.card CovariantObservableBilinearChannel = 16
  spinorNormalization : covariantObservableSpinorChannelNormalization = (1 / 4 : ℂ)
  tensorNormalization : covariantObservableTensorPairNormalization = (1 / 2 : ℂ)
  gammaFive : CompleteBilinearCertificate
  sigmaDiagonal : ∀ mu z, covariantSpinorSigma mu mu z = 0
  sigmaAntisymmetric : ∀ mu nu z,
    covariantSpinorSigma nu mu z = fun component => -covariantSpinorSigma mu nu z component
  fierzCompleteness : ∀ a b c d,
    standardCell4Basis d a * standardCell4Basis b c =
      covariantObservableSpinorChannelNormalization *
        (standardCell4Basis b a * standardCell4Basis d c +
          covariantSpinorOperatorEntry covariantObservableGammaFive a b *
            covariantSpinorOperatorEntry covariantObservableGammaFive c d +
          (∑ mu : Fin 4,
            covariantSpinorOperatorEntry (covariantSpinorGamma mu) a b *
              covariantSpinorOperatorEntry (covariantObservableGammaLower mu) c d) -
          (∑ mu : Fin 4,
            covariantSpinorOperatorEntry (covariantObservableAxialUpper mu) a b *
              covariantSpinorOperatorEntry (covariantObservableAxialLower mu) c d) +
          covariantObservableTensorPairNormalization * ∑ mu : Fin 4, ∑ nu : Fin 4,
            covariantSpinorOperatorEntry (covariantSpinorSigma mu nu) a b *
              covariantSpinorOperatorEntry (covariantObservableSigmaLower mu nu) c d)

theorem covariant_observable_bilinear_clifford_closure :
    BilinearCliffordClosureCertificate where
  channelCount := covariant_observable_bilinear_channel_count
  spinorNormalization := covariant_observable_spinor_channel_normalization_eq_quarter
  tensorNormalization := covariant_observable_tensor_pair_normalization_eq_half
  gammaFive := complete_bilinears
  sigmaDiagonal := covariant_observable_sigma_diagonal_zero
  sigmaAntisymmetric := covariant_observable_sigma_antisymmetric
  fierzCompleteness := covariant_observable_fierz_completeness

end
end LeanDirac
