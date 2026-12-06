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

public import LeanPool.LatticeDiracDerivation.SpinorSectorBasis

/-!
# covariant spin sums

The sums are built from the two native-channel branch bases.  With the
repository normalization `u ^ dagger u = energy` and `ubar u = mass`, the
standard covariant numerators carry a factor of one half.
-/

@[expose] public section


namespace LeanDirac

noncomputable section
open Complex BigOperators

/-- A matrix entry obtained by applying a linear operator to a standard basis state. -/
def covariantSpinorOperatorEntry
    (operator : CubicalCell4 → CubicalCell4)
    (row column : Fin 4) : ℂ :=
  operator (standardCell4Basis column) row

/-- A matrix entry of the covariant spinor outer product. -/
def covariantSpinorCovariantOuterEntry
    (left right : CubicalCell4) (row column : Fin 4) : ℂ :=
  left row * covariantSpinorDiracAdjointComponent right column

/-- The sum over the two positive-energy spin states. -/
def covariantSpinorPositiveSpinSum
    (mass energy px py pz : ℝ) (row column : Fin 4) : ℂ :=
  ∑ spin : Fin 2,
    covariantSpinorCovariantOuterEntry
      (covariantSpinorPositiveSpinor mass energy px py pz spin)
      (covariantSpinorPositiveSpinor mass energy px py pz spin) row column

/-- The sum over the two antiparticle spin states. -/
def covariantSpinorAntiparticleSpinSum
    (mass energy px py pz : ℝ) (row column : Fin 4) : ℂ :=
  ∑ spin : Fin 2,
    covariantSpinorCovariantOuterEntry
      (covariantSpinorAntiparticleSpinor mass energy px py pz spin)
      (covariantSpinorAntiparticleSpinor mass energy px py pz spin) row column

/-- The standard covariant numerator for the positive-energy branch. -/
def covariantSpinorPositiveCovariantNumerator
    (mass energy px py pz : ℝ) (row column : Fin 4) : ℂ :=
  (1 / 2 : ℂ) *
    (covariantSpinorOperatorEntry (covariantSpinorMomentumSlash energy px py pz) row column +
      (mass : ℂ) * standardCell4Basis column row)

/-- The standard covariant numerator for the antiparticle branch. -/
def covariantSpinorAntiparticleCovariantNumerator
    (mass energy px py pz : ℝ) (row column : Fin 4) : ℂ :=
  (1 / 2 : ℂ) *
    (covariantSpinorOperatorEntry (covariantSpinorMomentumSlash energy px py pz) row column -
      (mass : ℂ) * standardCell4Basis column row)

private theorem covariant_spinor_scale_ratio_half
    (mass energy : ℝ) (hpositive : 0 < energy + mass) :
    positiveFrequencyScale mass energy *
        positiveFrequencyRatio mass energy = 1 / 2 := by
  have hdenom : energy + mass ≠ 0 := ne_of_gt hpositive
  have hscale := positive_frequency_scale_square mass energy
    (le_of_lt hpositive)
  rw [positiveFrequencyRatio]
  field_simp [hdenom]
  nlinarith

private theorem covariant_spinor_ratio_square_momentum_square
    (mass energy px py pz : ℝ)
    (hpositive : 0 < energy + mass)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) :
    positiveFrequencyRatio mass energy ^ 2 *
        (px ^ 2 + py ^ 2 + pz ^ 2) = (energy - mass) / 2 := by
  have hdenom : energy + mass ≠ 0 := ne_of_gt hpositive
  have hscale := positive_frequency_scale_square mass energy
    (le_of_lt hpositive)
  rw [positiveFrequencyRatio]
  field_simp [hdenom]
  nlinarith

private structure CovariantSpinorSpinSumNormalizationFacts
    (mass energy px py pz : ℝ) : Prop where
  scaleSq :
    (positiveFrequencyScale mass energy : ℂ) ^ 2 =
      ((energy : ℂ) + (mass : ℂ)) / 2
  scaleRatio :
    (positiveFrequencyScale mass energy : ℂ) *
      (positiveFrequencyRatio mass energy : ℂ) = 1 / 2
  lowerSq :
    (positiveFrequencyRatio mass energy : ℂ) ^ 2 * (px : ℂ) ^ 2 +
        (positiveFrequencyRatio mass energy : ℂ) ^ 2 * (py : ℂ) ^ 2 +
        (positiveFrequencyRatio mass energy : ℂ) ^ 2 * (pz : ℂ) ^ 2 =
      ((energy : ℂ) - (mass : ℂ)) / 2
  crossLeft : ∀ z : ℂ,
    (positiveFrequencyRatio mass energy : ℂ) * z *
        (positiveFrequencyScale mass energy : ℂ) = z / 2
  crossRight : ∀ z : ℂ,
    (positiveFrequencyRatio mass energy : ℂ) *
        (positiveFrequencyScale mass energy : ℂ) * z = z / 2

private theorem covariant_spinor_spin_sum_normalization_facts
    (mass energy px py pz : ℝ)
    (hpositive : 0 < energy + mass)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) :
    CovariantSpinorSpinSumNormalizationFacts mass energy px py pz := by
  have hscale := positive_frequency_scale_square mass energy
    (le_of_lt hpositive)
  have hcross := covariant_spinor_scale_ratio_half mass energy hpositive
  have hlower := covariant_spinor_ratio_square_momentum_square
    mass energy px py pz hpositive hshell
  have hscaleC :
      (positiveFrequencyScale mass energy : ℂ) ^ 2 =
        (((energy + mass) / 2 : ℝ) : ℂ) := by exact_mod_cast hscale
  have hcrossC :
      (positiveFrequencyScale mass energy : ℂ) *
        (positiveFrequencyRatio mass energy : ℂ) = (1 / 2 : ℂ) := by
    calc
      _ = ((positiveFrequencyScale mass energy *
          positiveFrequencyRatio mass energy : ℝ) : ℂ) := by push_cast; rfl
      _ = (((1 / 2 : ℝ)) : ℂ) := by rw [hcross]
      _ = (1 / 2 : ℂ) := by norm_num
  have hlowerC :
      (positiveFrequencyRatio mass energy : ℂ) ^ 2 *
          ((px : ℂ) ^ 2 + (py : ℂ) ^ 2 + (pz : ℂ) ^ 2) =
        (((energy - mass) / 2 : ℝ) : ℂ) := by exact_mod_cast hlower
  push_cast at hscaleC hlowerC
  have hlowerExpanded :
      (positiveFrequencyRatio mass energy : ℂ) ^ 2 * (px : ℂ) ^ 2 +
          (positiveFrequencyRatio mass energy : ℂ) ^ 2 * (py : ℂ) ^ 2 +
          (positiveFrequencyRatio mass energy : ℂ) ^ 2 * (pz : ℂ) ^ 2 =
        ((energy : ℂ) - (mass : ℂ)) / 2 := by
    linear_combination hlowerC
  refine ⟨hscaleC, hcrossC, hlowerExpanded, ?_, ?_⟩
  · intro z
    calc
      _ = z * ((positiveFrequencyScale mass energy : ℂ) *
          (positiveFrequencyRatio mass energy : ℂ)) := by ring
      _ = z / 2 := by rw [hcrossC]; ring
  · intro z
    calc
      _ = ((positiveFrequencyScale mass energy : ℂ) *
          (positiveFrequencyRatio mass energy : ℂ)) * z := by ring
      _ = z / 2 := by rw [hcrossC]; ring

theorem covariant_spinor_positive_covariant_spin_sum
    (mass energy px py pz : ℝ)
    (hpositive : 0 < energy + mass)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) :
    covariantSpinorPositiveSpinSum mass energy px py pz =
      covariantSpinorPositiveCovariantNumerator mass energy px py pz := by
  have facts := covariant_spinor_spin_sum_normalization_facts
    mass energy px py pz hpositive hshell
  have hlowerNegativeX :
      -((positiveFrequencyRatio mass energy : ℂ) ^ 2 * (px : ℂ) ^ 2) -
          (positiveFrequencyRatio mass energy : ℂ) ^ 2 * (py : ℂ) ^ 2 -
          (positiveFrequencyRatio mass energy : ℂ) ^ 2 * (pz : ℂ) ^ 2 =
        (energy : ℂ) * (-1 / 2) + (mass : ℂ) * (1 / 2) := by
    linear_combination -facts.lowerSq
  have hlowerNegativeZ :
      -((positiveFrequencyRatio mass energy : ℂ) ^ 2 * (pz : ℂ) ^ 2) -
          (positiveFrequencyRatio mass energy : ℂ) ^ 2 * (px : ℂ) ^ 2 -
          (positiveFrequencyRatio mass energy : ℂ) ^ 2 * (py : ℂ) ^ 2 =
        (energy : ℂ) * (-1 / 2) + (mass : ℂ) * (1 / 2) := by
    linear_combination -facts.lowerSq
  funext row column
  fin_cases row <;> fin_cases column <;>
    simp [covariantSpinorPositiveSpinSum, covariantSpinorPositiveCovariantNumerator,
      covariantSpinorCovariantOuterEntry, covariantSpinorDiracAdjointComponent,
      covariantSpinorPositiveSpinor, covariantSpinorTwoChannelBasis, covariantSpinorOperatorEntry,
      covariantSpinorMomentumSlash, covariantSpinorCovariantMomentum, covariantSpinorGamma,
      cubicalGammaTime, cubicalGammaSpace, cubicalAlpha,
      normalizedPositiveFrequencyEmbedding, positivePauliSpatial,
      cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ,
      standardCell4Basis, Fin.sum_univ_four] <;>
    ring_nf
  all_goals try rw [Complex.I_sq]
  all_goals try ring_nf
  all_goals try rw [facts.scaleSq]
  all_goals try rw [facts.scaleRatio]
  all_goals try rw [facts.crossLeft]
  all_goals try rw [facts.crossRight]
  all_goals try rw [hlowerNegativeX]
  all_goals try rw [hlowerNegativeZ]
  all_goals first
    | linear_combination facts.scaleRatio
    | linear_combination facts.lowerSq
    | linear_combination facts.scaleSq
    | ring

theorem covariant_spinor_antiparticle_covariant_spin_sum
    (mass energy px py pz : ℝ)
    (hpositive : 0 < energy + mass)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) :
    covariantSpinorAntiparticleSpinSum mass energy px py pz =
      covariantSpinorAntiparticleCovariantNumerator mass energy px py pz := by
  have facts := covariant_spinor_spin_sum_normalization_facts
    mass energy px py pz hpositive hshell
  funext row column
  fin_cases row <;> fin_cases column <;>
    simp [covariantSpinorAntiparticleSpinSum, covariantSpinorAntiparticleCovariantNumerator,
      covariantSpinorCovariantOuterEntry, covariantSpinorDiracAdjointComponent,
      covariantSpinorAntiparticleSpinor, covariantSpinorTwoChannelBasis,
      covariantSpinorOperatorEntry,
      covariantSpinorMomentumSlash, covariantSpinorCovariantMomentum, covariantSpinorGamma,
      cubicalGammaTime, cubicalGammaSpace, cubicalAlpha,
      normalizedNegativeFrequencyEmbedding, positivePauliSpatial,
      cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ,
      standardCell4Basis, Fin.sum_univ_four] <;>
    ring_nf
  all_goals try rw [Complex.I_sq]
  all_goals try ring_nf
  all_goals try rw [facts.scaleSq]
  all_goals try rw [facts.scaleRatio]
  all_goals try rw [facts.crossLeft]
  all_goals try rw [facts.crossRight]
  all_goals try rw [facts.lowerSq]
  all_goals first
    | linear_combination facts.scaleRatio
    | linear_combination facts.lowerSq
    | linear_combination facts.scaleSq
    | ring

/-- Certificate identifying both explicit spin sums with their covariant numerators. -/
structure CovariantSpinSumCertificate : Prop where
  positive : ∀ mass energy px py pz,
    0 < energy + mass →
    energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 →
      covariantSpinorPositiveSpinSum mass energy px py pz =
        covariantSpinorPositiveCovariantNumerator mass energy px py pz
  antiparticle : ∀ mass energy px py pz,
    0 < energy + mass →
    energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 →
      covariantSpinorAntiparticleSpinSum mass energy px py pz =
        covariantSpinorAntiparticleCovariantNumerator mass energy px py pz

theorem covariant_spinor_covariant_spin_sums : CovariantSpinSumCertificate where
  positive := covariant_spinor_positive_covariant_spin_sum
  antiparticle := covariant_spinor_antiparticle_covariant_spin_sum

end
end LeanDirac
